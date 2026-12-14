//! The schema compiler: from parsed modules to a [`Schema`].
//!
//! One walk over the chosen modules builds the nodes: a `uses` compiles its grouping's statements
//! in place, an augment compiles its statements into the target. What cannot be compiled becomes a
//! diagnostic, and the rest is compiled anyway.
//!
//! A large schema is compiled in parallel. The statements are divided into jobs, each a run of
//! sibling statements; every thread compiles jobs into nodes of its own, and the results are
//! spliced together in statement order. The schema is the one a single thread makes, node for node.

use std::borrow::Cow;
use std::collections::HashSet;
use std::hash::{BuildHasherDefault, Hash, Hasher};
use std::ops::Range;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::OnceLock;
use std::thread;

use crate::modules::{split, Modules};
use crate::parse::{File, Kw};
use crate::pattern::Pattern;
use crate::feature;
use crate::schema::{flag, name_key, span, steps, text_of, Node, NodeData, NodeKind, Schema, Span, ROOT};
use crate::types::{parse_decimal, parse_ranges, BaseType, TypeData};
use crate::{Diagnostic, Fx, Map, Str, NONE};

/// Nesting limit for nodes and groupings, to protect the stack.
const MAX_DEPTH: u32 = 200;
/// Nesting limit for the types written inside one `type` statement.
const MAX_NESTING: u32 = 16;
/// Typedefs resolved inside one another before `Compiler::deepest_first` takes over.
const MAX_CHAIN: u32 = 8;
/// The most types a union can have.
const MAX_UNION: usize = 256;
/// The most nodes a schema can have: a few groupings that each use another twice make billions.
const MAX_NODES: usize = 1 << 24;
/// Nodes a thread makes between its reports to `Shared::made`.
const BATCH: usize = 4096;
const MAX_DIAGNOSTICS: usize = 1000;
/// Statements below which a compile stays on one thread.
const PARALLEL: u64 = 4096;
/// The smallest job, in statements.
const MIN_JOB: u32 = 256;
/// Jobs per thread, so that uneven jobs balance out.
const JOBS_PER_THREAD: u64 = 8;
/// Nodes per thread when the finished tree is indexed.
const SPREAD: usize = 4096;

/// What a node inherits from where it is compiled.
#[derive(Clone, Copy)]
struct Env {
    /// The module the node will belong to.
    module: u16,
    config: bool,
    /// The span of `Compiler::inherited` with the `when` and `if-feature` of the enclosing `uses`
    /// or `augment`, which its top-level nodes take on.
    inherit: Span,
}

/// A node's children while the tree is built: a linked list, as augments add to any node at any time.
struct Links {
    first: u32,
    last: u32,
    next: u32,
}

fn node_kind(kw: Kw) -> Option<NodeKind> {
    Some(match kw {
        Kw::Container => NodeKind::Container,
        Kw::List => NodeKind::List,
        Kw::Leaf => NodeKind::Leaf,
        Kw::LeafList => NodeKind::LeafList,
        Kw::Choice => NodeKind::Choice,
        Kw::Case => NodeKind::Case,
        Kw::Anydata => NodeKind::AnyData,
        Kw::Anyxml => NodeKind::AnyXml,
        Kw::Rpc => NodeKind::Rpc,
        Kw::Action => NodeKind::Action,
        Kw::Notification => NodeKind::Notification,
        Kw::Input => NodeKind::Input,
        Kw::Output => NodeKind::Output,
        _ => return None,
    })
}

/// Whether the contents of a node are configuration, given whether its surroundings are.
fn config_in(f: &File, stmt: u32, kind: NodeKind, around: bool) -> bool {
    // Nothing in an RPC, an action or a notification is configuration.
    let operation = matches!(kind, NodeKind::Rpc | NodeKind::Action | NodeKind::Notification | NodeKind::Input | NodeKind::Output);
    let own = f.children(stmt).filter(|&c| f.stmts[c as usize].kw == Kw::Config).last();
    own.map_or(around && !operation, |c| f.arg(c) == "true")
}

/// An `if-feature` argument with each prefix replaced by its module's name, as `feature::holds`
/// expects: a prefix means nothing outside its file.
fn if_feature(ms: &Modules, file: u32, stmt: u32) -> String {
    let expr = ms.files[file as usize].arg(stmt);
    let mut out = String::new();
    for token in feature::tokens(&expr) {
        if !out.is_empty() && !out.ends_with('(') && token != ")" {
            out.push(' ');
        }
        if matches!(token, "(" | ")" | "not" | "and" | "or") {
            out.push_str(token);
            continue;
        }
        let (prefix, name) = split(token);
        // An unknown prefix stays, naming a feature that no module has.
        out.push_str(ms.module_of(file, prefix).map_or(prefix.unwrap_or(""), |m| &ms.info[m as usize].name));
        out.push(':');
        out.push_str(name);
    }
    out
}

/// A leafref `path` argument with whitespace removed and each prefix replaced by its module's name,
/// as `leafref_target` expects.
fn leafref_path(ms: &Modules, file: u32, stmt: u32) -> String {
    let arg = ms.files[file as usize].arg(stmt);
    let mut out = String::with_capacity(arg.len() * 2);
    // The last prefix resolved and its module: most paths use one prefix throughout.
    let mut known = ("", "");
    let mut rest = &*arg;
    while !rest.is_empty() {
        let end = rest.find(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | '-' | '.'))).unwrap_or(rest.len());
        let (word, after) = rest.split_at(end);
        // A word before a colon is a prefix; an unknown one stays.
        if after.starts_with(':') && word != known.0 {
            known = (word, ms.module_of(file, Some(word)).map_or(word, |m| &ms.info[m as usize].name));
        }
        out.push_str(if after.starts_with(':') { known.1 } else { word });
        let mut after = after.chars();
        out.extend(after.next().filter(|c| !c.is_whitespace()));
        rest = after.as_str();
    }
    out
}

/// Says which features are on, by module and feature name.
type Features<'a> = &'a (dyn Fn(&str, &str) -> bool + Sync);

/// The identities of all modules, and which are derived from which.
#[derive(Default)]
struct Identities<'a> {
    /// (module file, name) to id.
    ids: Map<(u32, Cow<'a, str>), u32>,
    names: Vec<Cow<'a, str>>,
    /// For each identity, those that have it as a base.
    derived: Vec<Vec<u32>>,
}

impl<'a> Identities<'a> {
    fn id(&mut self, module: u32, name: Cow<'a, str>) -> u32 {
        let next = self.names.len() as u32;
        let id = *self.ids.entry((module, name.clone())).or_insert(next);
        if id == next {
            self.names.push(name);
            self.derived.push(Vec::new());
        }
        id
    }
}

/// Read-only state shared by the threads of a compile.
struct Shared<'a> {
    ms: &'a Modules,
    /// Which features are on; all of them if `None`.
    features: Option<Features<'a>>,
    /// The latest-revision file of each module and submodule, in file order (which is path order),
    /// so that the result does not depend on hash-map order.
    latest: Vec<u32>,
    /// By file: whether its module is being compiled.
    selected: Vec<bool>,
    /// The files of the modules that nodes can belong to, in the order of `Schema::modules`.
    mains: Vec<u32>,
    /// By file: the index of its module in `mains`.
    module_ids: Vec<u16>,
    /// By file: the latest-revision file of its module. Nodes, identities and features come from
    /// the latest revision, whichever one an import names.
    canon: Vec<u32>,
    identities: Identities<'a>,
    /// Thread count. Defaults to the core count, queried lazily: the query costs more than
    /// compiling a small module.
    threads: OnceLock<usize>,
    /// Job size override, for tests.
    job: Option<u32>,
    /// `MAX_NODES`, or less in tests.
    max_nodes: usize,
    /// A lower bound of the nodes made so far, while threads compile jobs.
    made: AtomicUsize,
    /// Whether there are more nodes than `max_nodes`: nothing more is compiled.
    full: AtomicBool,
}

impl<'a> Shared<'a> {
    fn threads(&self) -> usize {
        *self.threads.get_or_init(|| thread::available_parallelism().map_or(1, |n| n.get()))
    }

    fn full(&self) -> bool {
        self.full.load(Ordering::Relaxed)
    }

    fn new(ms: &'a Modules, roots: &dyn Fn(&str) -> bool, features: Option<Features<'a>>, forced: Forced) -> Shared<'a> {
        let mut latest: Vec<u32> = ms.by_name.values().copied().collect();
        latest.sort_unstable();
        let mut selected = vec![false; ms.info.len()];
        for &f in &latest {
            selected[f as usize] = !ms.info[f as usize].submodule && roots(&ms.info[f as usize].name);
        }
        let mut canon: Vec<u32> = ms.info.iter().map(|info| info.main).collect();
        // The usual case of one revision per module needs no lookups.
        if latest.len() != ms.info.len() {
            for main in &mut canon {
                *main = ms.by_name.get(&ms.info[*main as usize].name).map_or(*main, |&f| ms.info[f as usize].main);
            }
        }
        let mains: Vec<u32> = (0..ms.info.len() as u32).filter(|&f| canon[f as usize] == f).collect();
        let mut module_ids = vec![0; ms.info.len()];
        for (id, &main) in mains.iter().enumerate() {
            module_ids[main as usize] = id.min(u16::MAX as usize) as u16;
        }
        for f in 0..ms.info.len() {
            module_ids[f] = module_ids[canon[f] as usize];
        }

        let mut identities = Identities::default();
        for &f in &latest {
            let file = &ms.files[f as usize];
            let main = ms.info[f as usize].main;
            let of = |c: &u32, kw: Kw| file.stmts[*c as usize].kw == kw;
            for c in file.children(0).filter(|c| of(c, Kw::Identity)) {
                // An identity disabled by a feature is left out.
                let on = |features: Features| file.children(c).filter(|i| of(i, Kw::IfFeature)).all(|i| feature::holds(&if_feature(ms, f, i), features));
                if !features.map_or(true, on) {
                    continue;
                }
                let id = identities.id(main, file.arg(c));
                for b in file.children(c).filter(|b| of(b, Kw::Base)) {
                    let (module, name) = match file.arg(b) {
                        Cow::Borrowed(name) => (ms.module_of(f, split(name).0), Cow::Borrowed(split(name).1)),
                        Cow::Owned(name) => (ms.module_of(f, split(&name).0), Cow::Owned(split(&name).1.to_string())),
                    };
                    if let Some(module) = module {
                        let base = identities.id(canon[module as usize], name);
                        identities.derived[base as usize].push(id);
                    }
                }
            }
        }
        Shared {
            ms,
            features,
            latest,
            selected,
            mains,
            module_ids,
            canon,
            identities,
            threads: forced.threads.map(OnceLock::from).unwrap_or_default(),
            job: forced.job,
            max_nodes: forced.nodes.unwrap_or(MAX_NODES),
            made: AtomicUsize::new(0),
            full: AtomicBool::new(false),
        }
    }
}

/// What a test sets in place of the defaults: thread count, job size and node limit.
#[derive(Clone, Copy, Default)]
struct Forced {
    threads: Option<usize>,
    job: Option<u32>,
    nodes: Option<usize>,
}

impl Modules {
    /// Compiles the modules whose name `roots` accepts into one schema; their top-level nodes
    /// become the children of [`Schema::root`]. Augments, deviations, typedefs, groupings and
    /// identities are taken from every loaded module.
    ///
    /// Reads no file, so it can be called again for other roots, or from several threads. A large
    /// schema is compiled on all cores.
    pub fn compile(&self, roots: impl Fn(&str) -> bool) -> Schema {
        self.build(&roots, None, Forced::default())
    }

    /// Like [`compile`](Modules::compile), for a device with only some of the features:
    /// `enabled(module, feature)` says which. What an `if-feature` rules out is left out: nodes,
    /// enum and bit names, identities, whole `uses` and `augment`.
    pub fn compile_with_features(&self, roots: impl Fn(&str) -> bool, enabled: impl Fn(&str, &str) -> bool + Sync) -> Schema {
        self.build(&roots, Some(&enabled), Forced::default())
    }

    /// The features the modules define, as (module, feature), sorted.
    pub fn features(&self) -> Vec<(String, String)> {
        let mut all = Vec::new();
        for &f in self.by_name.values() {
            let (file, info) = (&self.files[f as usize], &self.info[f as usize]);
            let module = &self.info[info.main as usize].name;
            let features = file.children(0).filter(|&c| file.stmts[c as usize].kw == Kw::Feature);
            all.extend(features.map(|c| (module.clone(), file.arg(c).into_owned())));
        }
        all.sort_unstable();
        all
    }

    /// [`compile`](Modules::compile), with what a test forces.
    fn build(&self, roots: &dyn Fn(&str) -> bool, features: Option<Features>, forced: Forced) -> Schema {
        let sh = Shared::new(self, roots, features, forced);
        let mut c = Compiler::new(&sh);
        // The root needs some module: the first compiled one.
        let first = sh.latest.iter().find(|&&f| sh.selected[f as usize]).map_or(u16::MAX, |&f| sh.module_ids[f as usize]);
        c.push(NodeData { flags: flag::CONFIG, ..NodeData::new(NodeKind::Container, NONE, first) });
        c.roots();
        c.augments();
        c.deviations();
        c.finish()
    }
}

/// A run of sibling statements to compile into one node.
#[derive(Clone, Copy)]
struct Job {
    file: u32,
    /// The statement they are in.
    stmt: u32,
    from: u32,
    to: u32,
    /// The node's index in `Plan::slots`.
    slot: u32,
    /// The node's kind, and whether it is configuration.
    kind: NodeKind,
    config: bool,
    module: u16,
    /// Whether `stmt` is an augment, whose `when` and `if-feature` its nodes inherit.
    inherit: bool,
    depth: u32,
}

/// A step of a plan. Steps are in statement order.
enum Step {
    /// Create the node of a statement too large for one job and put it in `slot`; the steps that
    /// follow fill it. `at` is the job the statement would have been part of.
    Open { at: Job, stmt: u32, kind: NodeKind, slot: u32 },
    /// Compile a job, or splice in what a thread made of it.
    Job(usize),
    /// Finish the node in a slot once its contents are in: see `Compiler::close`.
    Close { file: u32, slot: u32 },
    /// Apply an augment whose target did not exist when the plan was made, if it does by now.
    Augment(usize),
}

/// Work divided into jobs for the threads.
struct Plan {
    steps: Vec<Step>,
    jobs: Vec<Job>,
    /// The node each job compiles into, with its `key` statement. `NONE` until an `Open` step
    /// creates the node.
    slots: Vec<(u32, Option<u32>)>,
    /// Job size in statements; a larger node statement is split.
    job: u32,
    parallel: bool,
}

impl Plan {
    /// A plan for about `weight` statements.
    fn new(sh: &Shared, weight: u64) -> Plan {
        let parallel = (weight >= PARALLEL || sh.job.is_some()) && sh.threads() > 1;
        let even = |threads: usize| (weight / (threads as u64 * JOBS_PER_THREAD)).min(u32::MAX as u64) as u32;
        let job = if parallel { sh.job.unwrap_or(even(sh.threads()).max(MIN_JOB)) } else { u32::MAX };
        Plan { steps: Vec::new(), jobs: Vec::new(), slots: Vec::new(), job, parallel }
    }

    fn slot(&mut self, node: u32) -> u32 {
        self.slots.push((node, None));
        self.slots.len() as u32 - 1
    }
}

/// The lengths of the vectors a job appends to.
#[derive(Clone, Copy, Default)]
struct Marks {
    nodes: u32,
    keys: u32,
    defaults: u32,
    others: u32,
    diags: u32,
}

/// A string interner over a text buffer, which owns the strings.
#[derive(Default)]
struct Interned {
    /// Open-addressing table of (hash, string), at most half full; `Str::NONE` marks a free slot.
    slots: Vec<(u32, Str)>,
    taken: usize,
}

impl Interned {
    /// The first slot probed for a hash. The high bits of an Fx hash are the well-mixed ones.
    fn start(&self, hash: u32) -> usize {
        (hash >> (32 - self.slots.len().trailing_zeros())) as usize
    }

    /// Returns `s` in `text`, appending it if it is new.
    fn intern(&mut self, text: &mut String, s: &str) -> Str {
        if self.taken * 2 >= self.slots.len() {
            let free = vec![(0, Str::NONE); (self.slots.len() * 2).max(64)];
            let old = std::mem::replace(&mut self.slots, free);
            for slot in old.into_iter().filter(|slot| !slot.1.is_none()) {
                let mut i = self.start(slot.0);
                while !self.slots[i].1.is_none() {
                    i = (i + 1) % self.slots.len();
                }
                self.slots[i] = slot;
            }
        }
        let mut hasher = Fx::default();
        hasher.write(s.as_bytes());
        let hash = (hasher.finish() >> 32) as u32;
        let mut i = self.start(hash);
        loop {
            let (known_hash, known) = self.slots[i];
            if known.is_none() {
                break;
            }
            if known_hash == hash && known.len as usize == s.len() && text_of(text, known) == s {
                return known;
            }
            i = (i + 1) % self.slots.len();
        }
        if text.len() + s.len() >= NONE as usize {
            return Str::NONE;
        }
        let at = Str { off: text.len() as u32, len: s.len() as u32 };
        text.push_str(s);
        self.slots[i] = (hash, at);
        self.taken += 1;
        at
    }
}

/// Runs `each` over consecutive ranges of `0..count`, on up to `threads` threads, and returns the
/// results in order.
fn spread<T: Send>(threads: usize, count: usize, each: impl Fn(Range<usize>) -> T + Sync) -> Vec<T> {
    let pieces = threads.min(count / SPREAD).max(1);
    let size = count / pieces + 1;
    let stretch = |k: usize| (k * size).min(count)..((k + 1) * size).min(count);
    let each = &each;
    thread::scope(|scope| {
        let others: Vec<_> = (1..pieces).map(|k| scope.spawn(move || each(stretch(k)))).collect();
        let mut all = vec![each(stretch(0))];
        all.extend(others.into_iter().map(|other| other.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic))));
        all
    })
}

/// One thread's output: nodes, text and types as numbered by its own compiler.
struct Part<'a> {
    c: Compiler<'a>,
    /// The offsets of its text and types in the main compiler, once taken.
    text: u32,
    types: u32,
    taken: bool,
}

/// Rebases a part's string onto the main compiler's text.
fn moved(s: Str, base: u32) -> Str {
    Str { off: s.off.checked_add(base).unwrap_or(NONE), len: s.len }
}

struct Compiler<'a> {
    sh: &'a Shared<'a>,
    nodes: Vec<NodeData>,
    links: Vec<Links>,
    keys: Vec<u32>,
    defaults: Vec<Str>,
    others: Vec<(Str, Str)>,
    inherited: Vec<(Str, Str)>,
    types: Vec<TypeData>,
    /// Type hash to type id, for deduplication.
    type_ids: Map<u64, u32>,
    /// The unrestricted built-in types, by `BaseType`.
    builtins: [u32; 19],
    /// Typedef statement (file, index) to its type; `NONE` while it is being compiled.
    typedefs: Map<(u32, u32), u32>,
    /// `type` statement of a grouping to its type. A grouping is compiled at every `uses`; this and
    /// the two caches below keep its types and text from being rebuilt each time.
    type_stmts: Map<(u32, u32), u32>,
    /// Statement to its text: a description inside a grouping, an `if-feature` expression.
    texts: Map<(u32, u32), Str>,
    /// Statement of a grouping to its (keyword, argument), as `other` returns them.
    pairs: Map<(u32, u32), (Str, Str)>,
    /// The text of each YANG keyword, by `Kw`.
    keywords: [Str; Kw::COUNT],
    patterns: Vec<Pattern>,
    /// (source, invert) to pattern id.
    pattern_ids: Map<(Str, bool), u32>,
    /// All text of the schema. Interned strings are unique; a part spliced in from another thread
    /// may repeat them.
    text: String,
    interned: Interned,
    /// Reusable buffer for building a string to intern.
    scratch: String,
    /// The groupings being expanded, outermost first.
    expanding: Vec<(u32, u32)>,
    depth: u32,
    /// How deep in the `type` statement of a node or typedef the type being compiled is.
    nesting: u32,
    /// How many typedefs are being resolved, one inside another.
    chain: u32,
    /// How many cycles of typedefs `deepest_first` has found.
    cycles: u32,
    /// Whether a node was unlinked, leaving unreachable entries in `nodes`.
    removed: bool,
    /// File, statement and message.
    diags: Vec<(u32, u32, String)>,
    /// File, statement and message hash of each of `diags`: a fault in a grouping shows at every
    /// use of it, and is reported once.
    reported: HashSet<(u32, u32, u64), BuildHasherDefault<Fx>>,
    /// `diags.len()` when the current job started.
    job_diags: usize,
    /// Whether this is a thread's compiler, which has only the nodes of its jobs.
    worker: bool,
    /// The length of `nodes` at which `checked` runs.
    check: usize,
}

impl<'a> Compiler<'a> {
    fn new(sh: &'a Shared<'a>) -> Compiler<'a> {
        Compiler {
            sh,
            nodes: Vec::new(),
            links: Vec::new(),
            keys: Vec::new(),
            defaults: Vec::new(),
            others: Vec::new(),
            inherited: Vec::new(),
            types: Vec::new(),
            type_ids: Map::default(),
            builtins: [NONE; 19],
            typedefs: Map::default(),
            type_stmts: Map::default(),
            texts: Map::default(),
            pairs: Map::default(),
            keywords: [Str::NONE; Kw::COUNT],
            patterns: Vec::new(),
            pattern_ids: Map::default(),
            text: String::new(),
            interned: Interned::default(),
            scratch: String::new(),
            expanding: Vec::new(),
            depth: 0,
            nesting: 0,
            chain: 0,
            cycles: 0,
            removed: false,
            diags: Vec::new(),
            reported: HashSet::default(),
            job_diags: 0,
            worker: false,
            check: sh.max_nodes,
        }
    }

    fn diag(&mut self, file: u32, stmt: u32, message: String) {
        let mut hasher = Fx::default();
        message.hash(&mut hasher);
        // The limit counts what is kept, so that a fault repeated does not use it up.
        if self.diags.len() - self.job_diags < MAX_DIAGNOSTICS && self.reported.insert((file, stmt, hasher.finish())) {
            self.diags.push((file, stmt, message));
        }
    }

    /// Reports a reference to a node that does not exist. Silent when compiling with features,
    /// which may rightly have removed it.
    fn missing(&mut self, file: u32, stmt: u32, message: String) {
        if self.sh.features.is_none() {
            self.diag(file, stmt, message);
        }
    }

    /// Whether two strings are equal. Equal text may be stored twice: see `text`.
    fn same(&self, a: Str, b: Str) -> bool {
        a == b || (!a.is_none() && !b.is_none() && text_of(&self.text, a) == text_of(&self.text, b))
    }

    // ---- text ----

    /// The interned argument of a statement.
    fn arg(&mut self, file: u32, stmt: u32) -> Str {
        let mut arg = std::mem::take(&mut self.scratch);
        arg.clear();
        self.sh.ms.files[file as usize].push_arg(stmt, &mut arg);
        let at = self.intern(&arg);
        self.scratch = arg;
        at
    }

    /// The interned keyword of a statement, cached per `Kw`.
    fn keyword(&mut self, file: u32, stmt: u32) -> Str {
        let f = &self.sh.ms.files[file as usize];
        let kw = f.stmts[stmt as usize].kw as usize;
        if self.keywords[kw].is_none() {
            self.keywords[kw] = self.intern(f.keyword(stmt));
        }
        self.keywords[kw]
    }

    fn intern(&mut self, s: &str) -> Str {
        self.interned.intern(&mut self.text, s)
    }

    fn description(&mut self, file: u32, stmt: u32) -> Str {
        let shared = !self.expanding.is_empty();
        if shared {
            if let Some(&known) = self.texts.get(&(file, stmt)) {
                return known;
            }
        }
        // Appended without interning: descriptions are long and seldom repeat.
        let from = self.text.len();
        self.sh.ms.files[file as usize].push_arg(stmt, &mut self.text);
        let text = if self.text.len() < NONE as usize {
            Str { off: from as u32, len: (self.text.len() - from) as u32 }
        } else {
            self.text.truncate(from);
            Str::NONE
        };
        if shared {
            self.texts.insert((file, stmt), text);
        }
        text
    }

    // ---- features ----

    /// The interned `if-feature` expression of a statement, as `if_feature` rewrites it.
    fn if_feature(&mut self, file: u32, stmt: u32) -> Str {
        if let Some(&known) = self.texts.get(&(file, stmt)) {
            return known;
        }
        let text = self.intern(&if_feature(self.sh.ms, file, stmt));
        self.texts.insert((file, stmt), text);
        text
    }

    /// Whether the `if-feature` statements of a statement hold.
    fn enabled(&mut self, file: u32, stmt: u32) -> bool {
        let Some(features) = self.sh.features else { return true };
        let ms = self.sh.ms;
        let f = &ms.files[file as usize];
        for c in f.children(stmt) {
            if f.stmts[c as usize].kw == Kw::IfFeature {
                let expr = self.if_feature(file, c);
                if !feature::holds(text_of(&self.text, expr), features) {
                    return false;
                }
            }
        }
        true
    }

    // ---- other statements ----

    /// The (keyword, argument) of a statement that a node keeps as written. An extension's keyword
    /// becomes `module-name:extension`.
    fn other(&mut self, file: u32, stmt: u32) -> (Str, Str) {
        let shared = !self.expanding.is_empty();
        if shared {
            if let Some(&known) = self.pairs.get(&(file, stmt)) {
                return known;
            }
        }
        let ms = self.sh.ms;
        let f = &ms.files[file as usize];
        let pair = match f.stmts[stmt as usize].kw {
            Kw::IfFeature => (self.keyword(file, stmt), self.if_feature(file, stmt)),
            Kw::Ext => {
                let (prefix, name) = split(f.keyword(stmt));
                let module = ms.module_of(file, prefix).map_or(prefix.unwrap_or(""), |m| &ms.info[m as usize].name);
                let mut keyword = std::mem::take(&mut self.scratch);
                keyword.clear();
                keyword.extend([module, ":", name]);
                let keyword_at = self.intern(&keyword);
                self.scratch = keyword;
                (keyword_at, self.arg(file, stmt))
            }
            _ => (self.keyword(file, stmt), self.arg(file, stmt)),
        };
        if shared {
            self.pairs.insert((file, stmt), pair);
        }
        pair
    }

    /// Appends statements to a node. `min-elements`, `max-elements` and `presence` replace the one
    /// already there.
    fn add_others(&mut self, node: u32, more: &[(Str, Str)]) {
        let mut all = span(&self.others, self.nodes[node as usize].others).to_vec();
        for &(keyword, arg) in more {
            if matches!(text_of(&self.text, keyword), "min-elements" | "max-elements" | "presence") {
                all.retain(|o| !self.same(o.0, keyword));
            }
            all.push((keyword, arg));
        }
        self.set_others(node, all);
    }

    fn set_others(&mut self, node: u32, all: Vec<(Str, Str)>) {
        self.nodes[node as usize].others = (self.others.len() as u32, all.len() as u32);
        self.others.extend(all);
    }

    /// Appends to `inherited` what the top-level nodes of a `uses` or `augment` take from it (its
    /// `when` and `if-feature`), after what they take from `outer`, and returns the span. The
    /// caller truncates `inherited` afterwards.
    fn inherit(&mut self, file: u32, stmt: u32, outer: Span) -> Span {
        let ms = self.sh.ms;
        let f = &ms.files[file as usize];
        let passed_on = |c: &u32| matches!(f.stmts[*c as usize].kw, Kw::When | Kw::IfFeature);
        if !f.children(stmt).any(|c| passed_on(&c)) {
            return outer;
        }
        let mark = self.inherited.len();
        self.inherited.extend_from_within(outer.0 as usize..(outer.0 + outer.1) as usize);
        for c in f.children(stmt).filter(passed_on) {
            let other = self.other(file, c);
            self.inherited.push(other);
        }
        (mark as u32, (self.inherited.len() - mark) as u32)
    }

    // ---- nodes ----

    fn push(&mut self, d: NodeData) -> u32 {
        if self.nodes.len() >= self.check {
            self.checked();
        }
        let id = self.nodes.len() as u32;
        let parent = d.parent;
        self.nodes.push(d);
        self.links.push(Links { first: NONE, last: NONE, next: NONE });
        if parent != NONE {
            self.link(parent, id, id);
        }
        id
    }

    /// Runs when `nodes` reaches `check`. The main compiler has every node, so has one too many. A
    /// thread reports the batch it made: the count is exact only once all jobs are spliced, but
    /// threads stop early when it is already too high.
    #[cold]
    fn checked(&mut self) {
        let sh = self.sh;
        if !self.worker || sh.made.fetch_add(BATCH, Ordering::Relaxed) + BATCH > sh.max_nodes {
            sh.full.store(true, Ordering::Relaxed);
        }
        if self.worker {
            self.check += BATCH;
        }
    }

    /// Puts a new node before the other children of its parent.
    fn push_first(&mut self, d: NodeData) -> u32 {
        let id = self.push(NodeData { parent: NONE, ..d });
        self.nodes[id as usize].parent = d.parent;
        let parent = &mut self.links[d.parent as usize];
        let first = std::mem::replace(&mut parent.first, id);
        if first == NONE {
            parent.last = id;
        }
        self.links[id as usize].next = first;
        id
    }

    /// Appends the nodes `first` to `last`, already chained to each other, to the children of
    /// `parent`.
    fn link(&mut self, parent: u32, first: u32, last: u32) {
        let before = self.links[parent as usize].last;
        if before == NONE {
            self.links[parent as usize].first = first;
        } else {
            self.links[before as usize].next = first;
        }
        self.links[parent as usize].last = last;
    }

    /// The child of `parent` called `name` (of `module`, if given) whose id is at least `from`.
    fn find(&self, parent: u32, name: &str, module: Option<u16>, from: u32) -> Option<u32> {
        let mut c = self.links[parent as usize].first;
        while c != NONE {
            let d = &self.nodes[c as usize];
            if c >= from && d.name.len as usize == name.len() && module.map_or(true, |m| m == d.module) && text_of(&self.text, d.name) == name {
                return Some(c);
            }
            c = self.links[c as usize].next;
        }
        None
    }

    /// The node at a descendant path below `parent`, as in a `refine` or the augment of a `uses`.
    /// The first step is looked for among the nodes the `uses` added, those from `first` on.
    fn descendant(&self, parent: u32, path: &str, first: u32) -> Option<u32> {
        let mut n = parent;
        for step in steps(path) {
            n = self.find(n, split(step).1, None, if n == parent { first } else { 0 })?;
        }
        (n != parent).then_some(n)
    }

    /// Compiles a statement into `parent`, if it is one that makes nodes.
    fn child(&mut self, file: u32, stmt: u32, parent: u32, env: Env) {
        match self.sh.ms.files[file as usize].stmts[stmt as usize].kw {
            Kw::Uses => self.uses(file, stmt, parent, env),
            kw => {
                if let Some(kind) = node_kind(kw) {
                    self.node(file, stmt, kind, parent, env);
                }
            }
        }
    }

    /// Compiles the schema nodes among the statements in `stmt` into `parent`.
    fn children(&mut self, file: u32, stmt: u32, parent: u32, env: Env) {
        let ms = self.sh.ms;
        for c in ms.files[file as usize].children(stmt) {
            self.child(file, c, parent, env);
        }
    }

    fn node(&mut self, file: u32, stmt: u32, kind: NodeKind, parent: u32, env: Env) {
        let Some((id, config, key)) = self.open(file, stmt, kind, parent, env) else { return };
        self.depth += 1;
        self.children(file, stmt, id, Env { module: env.module, config, inherit: (0, 0) });
        self.depth -= 1;
        self.close(file, id, key);
    }

    /// Finishes a node whose contents are compiled: a list resolves its keys, and an RPC or action
    /// gets the `input` and `output` it does not define (RFC 7950, 7.14), the `input` first.
    fn close(&mut self, file: u32, node: u32, key: Option<u32>) {
        if let Some(key) = key {
            self.list_keys(file, key, node);
        }
        if !matches!(self.nodes[node as usize].kind, NodeKind::Rpc | NodeKind::Action) {
            return;
        }
        let d = self.nodes[node as usize];
        for (kind, name) in [(NodeKind::Input, "input"), (NodeKind::Output, "output")] {
            let mut c = self.links[node as usize].first;
            while c != NONE && self.nodes[c as usize].kind != kind {
                c = self.links[c as usize].next;
            }
            if c == NONE {
                let name = self.intern(name);
                let made = NodeData { name, source: d.source, ..NodeData::new(kind, node, d.module) };
                if kind == NodeKind::Input {
                    self.push_first(made);
                } else {
                    self.push(made);
                }
            }
        }
    }

    /// Creates the node of a statement, without its contents. Returns the node, whether its
    /// contents are configuration, and its `key` statement; `None` if no node is made.
    fn open(&mut self, file: u32, stmt: u32, kind: NodeKind, mut parent: u32, env: Env) -> Option<(u32, bool, Option<u32>)> {
        if self.sh.full() {
            return None;
        }
        if self.depth >= MAX_DEPTH {
            self.diag(file, stmt, "nested too deeply".to_string());
            return None;
        }
        if !self.enabled(file, stmt) {
            return None;
        }
        let ms = self.sh.ms;
        let f = &ms.files[file as usize];
        // `input` and `output` take their keyword as name: paths refer to them by it.
        let unnamed = matches!(kind, NodeKind::Input | NodeKind::Output);
        let name = if unnamed { self.keyword(file, stmt) } else { self.arg(file, stmt) };
        // A node directly in a choice gets an implicit case of the same name.
        if self.nodes[parent as usize].kind == NodeKind::Choice && kind != NodeKind::Case {
            let mut case = NodeData::new(NodeKind::Case, parent, env.module);
            case.name = name;
            case.source = (file, f.offset(stmt));
            if env.config {
                case.flags |= flag::CONFIG;
            }
            parent = self.push(case);
        }

        let mut d = NodeData::new(kind, parent, env.module);
        d.name = name;
        d.source = (file, f.offset(stmt));
        // Nothing in an RPC, an action or a notification is configuration.
        let operation = matches!(kind, NodeKind::Rpc | NodeKind::Action | NodeKind::Notification | NodeKind::Input | NodeKind::Output);
        let mut config = env.config && !operation;
        let (mut ty, mut key) = (None, None);
        let first_default = self.defaults.len();
        let first_other = self.others.len();
        self.others.extend_from_slice(span(&self.inherited, env.inherit));
        for c in f.children(stmt) {
            match f.stmts[c as usize].kw {
                Kw::Config => {
                    config = f.arg(c) == "true";
                    d.flags |= flag::OWN_CONFIG;
                }
                Kw::Description => d.desc = self.description(file, c),
                Kw::Units => d.units = self.arg(file, c),
                Kw::Default => {
                    let value = self.arg(file, c);
                    self.defaults.push(value);
                }
                Kw::Type => ty = Some(c),
                Kw::Key => key = Some(c),
                Kw::Mandatory => {
                    if f.arg(c) == "true" {
                        d.flags |= flag::MANDATORY;
                    }
                }
                Kw::OrderedBy => {
                    if f.arg(c) == "user" {
                        d.flags |= flag::USER_ORDERED;
                    }
                }
                Kw::Status => match &*f.arg(c) {
                    "deprecated" => d.flags |= flag::DEPRECATED,
                    "obsolete" => d.flags |= flag::OBSOLETE,
                    _ => {}
                },
                kw @ (Kw::When | Kw::Must | Kw::IfFeature | Kw::Presence | Kw::MinElements | Kw::MaxElements | Kw::Unique | Kw::Ext) => {
                    if kw == Kw::Presence {
                        d.flags |= flag::PRESENCE;
                    }
                    let other = self.other(file, c);
                    self.others.push(other);
                }
                _ => {}
            }
        }
        debug_assert_eq!(config, config_in(f, stmt, kind, env.config));
        d.others = (first_other as u32, (self.others.len() - first_other) as u32);
        if let Some(t) = ty {
            d.ty = self.type_of(file, t);
        }
        d.defaults = (first_default as u32, (self.defaults.len() - first_default) as u32);
        if config {
            d.flags |= flag::CONFIG;
        }
        Some((self.push(d), config, key))
    }

    /// Resolves the leaves that a `key` statement names.
    fn list_keys(&mut self, file: u32, key: u32, list: u32) {
        let ms = self.sh.ms;
        let first = self.keys.len();
        for name in ms.files[file as usize].arg(key).split_whitespace() {
            match self.find(list, split(name).1, None, 0) {
                Some(leaf) => {
                    self.nodes[leaf as usize].flags |= flag::KEY;
                    self.keys.push(leaf);
                }
                None => self.missing(file, key, format!("the list has no leaf '{name}' to be its key")),
            }
        }
        self.nodes[list as usize].keys = (first as u32, (self.keys.len() - first) as u32);
    }

    fn uses(&mut self, file: u32, stmt: u32, parent: u32, env: Env) {
        if self.sh.full() {
            return;
        }
        let ms = self.sh.ms;
        let f = &ms.files[file as usize];
        let name = f.arg(stmt);
        let Some(grouping) = ms.definition(true, file, stmt, &name) else {
            self.diag(file, stmt, format!("unknown grouping '{name}'"));
            return;
        };
        let cycle = self.expanding.contains(&grouping);
        if cycle || self.depth >= MAX_DEPTH {
            let message = if cycle { format!("grouping '{name}' uses itself") } else { "nested too deeply".to_string() };
            self.diag(file, stmt, message);
            return;
        }
        if !self.enabled(file, stmt) {
            return;
        }
        let mark = self.inherited.len();
        let inherit = self.inherit(file, stmt, env.inherit);
        let first = self.nodes.len() as u32;
        self.expanding.push(grouping);
        self.depth += 1;
        self.children(grouping.0, grouping.1, parent, Env { inherit, ..env });
        self.depth -= 1;
        self.expanding.pop();
        self.inherited.truncate(mark);

        for c in f.children(stmt) {
            match f.stmts[c as usize].kw {
                Kw::Refine => self.refine(file, c, parent, first),
                Kw::Augment if self.enabled(file, c) => match self.descendant(parent, &f.arg(c), first) {
                    Some(target) => {
                        let config = self.nodes[target as usize].flags & flag::CONFIG != 0;
                        let inherit = self.inherit(file, c, (0, 0));
                        self.children(file, c, target, Env { module: env.module, config, inherit });
                        self.inherited.truncate(mark);
                    }
                    None => self.missing(file, c, format!("no '{}' to augment in grouping '{name}'", f.arg(c))),
                },
                _ => {}
            }
        }
    }

    /// Applies a `refine` of a `uses` in `parent` that added the nodes from `first` on.
    fn refine(&mut self, file: u32, stmt: u32, parent: u32, first: u32) {
        let ms = self.sh.ms;
        let f = &ms.files[file as usize];
        let Some(target) = self.descendant(parent, &f.arg(stmt), first) else {
            self.missing(file, stmt, format!("no '{}' to refine", f.arg(stmt)));
            return;
        };
        // An `if-feature` of the refine is one of the node.
        if !self.enabled(file, stmt) {
            self.unlink(target);
            return;
        }
        let t = target as usize;
        let (mut defaults, mut others) = (Vec::new(), Vec::new());
        for c in f.children(stmt) {
            match f.stmts[c as usize].kw {
                Kw::Description => {
                    let text = self.description(file, c);
                    self.nodes[t].desc = text;
                }
                Kw::Config => self.set_config(target, f.arg(c) == "true"),
                Kw::Default => {
                    let value = self.arg(file, c);
                    defaults.push(value);
                }
                Kw::Mandatory => {
                    if f.arg(c) == "true" {
                        self.nodes[t].flags |= flag::MANDATORY;
                    } else {
                        self.nodes[t].flags &= !flag::MANDATORY;
                    }
                }
                kw @ (Kw::Must | Kw::IfFeature | Kw::Presence | Kw::MinElements | Kw::MaxElements | Kw::Ext) => {
                    if kw == Kw::Presence {
                        self.nodes[t].flags |= flag::PRESENCE;
                    }
                    let other = self.other(file, c);
                    others.push(other);
                }
                _ => {}
            }
        }
        if !defaults.is_empty() {
            self.nodes[t].defaults = (self.defaults.len() as u32, defaults.len() as u32);
            self.defaults.extend(defaults);
        }
        if !others.is_empty() {
            self.add_others(target, &others);
        }
    }

    /// Sets a node's own `config`, as `refine` and `deviate` do, and passes it down to the
    /// descendants without one of their own.
    fn set_config(&mut self, node: u32, config: bool) {
        let set = |d: &mut NodeData| d.flags = if config { d.flags | flag::CONFIG } else { d.flags & !flag::CONFIG };
        set(&mut self.nodes[node as usize]);
        self.nodes[node as usize].flags |= flag::OWN_CONFIG;
        let mut todo = vec![node];
        while let Some(n) = todo.pop() {
            let mut c = self.links[n as usize].first;
            while c != NONE {
                if self.nodes[c as usize].flags & flag::OWN_CONFIG == 0 {
                    set(&mut self.nodes[c as usize]);
                    todo.push(c);
                }
                c = self.links[c as usize].next;
            }
        }
    }

    // ---- augments ----

    /// Whether an absolute schema path starts in a module that is being compiled.
    fn targets_selected(&self, file: u32, path: &str) -> bool {
        let first = steps(path).next().unwrap_or("");
        let main = self.sh.ms.module_of(file, split(first).0);
        main.is_some_and(|m| self.sh.selected[self.sh.canon[m as usize] as usize])
    }

    /// Compiles the top-level nodes of the chosen modules.
    fn roots(&mut self) {
        let sh = self.sh;
        let ms = sh.ms;
        // The file of each chosen module, and those of its submodules.
        let chosen = sh.latest.iter().filter(|&&f| sh.selected[f as usize]);
        let files: Vec<(u32, u32)> = chosen.flat_map(|&f| ms.info[f as usize].group.iter().map(move |&part| (f, part))).collect();
        // ponytail: a capacity guess of one node per eight statements, to avoid regrowth. Count the
        // node statements if it is ever far off.
        let (stmts, bytes) = files.iter().map(|f| &ms.files[f.1 as usize]).fold((0, 0), |(stmts, bytes), f| (stmts + f.stmts.len(), bytes + f.src.len()));
        self.nodes.reserve(stmts / 8);
        self.links.reserve(stmts / 8);
        self.text.reserve(bytes / 8);

        let mut plan = Plan::new(sh, files.iter().map(|f| self.weight_in(f.1, 0)).sum());
        let root = plan.slot(ROOT);
        for &(f, part) in &files {
            let to = ms.files[part as usize].stmts[0].end;
            self.plan(&mut plan, Job { file: part, stmt: 0, from: 1, to, slot: root, kind: NodeKind::Container, config: true, module: sh.module_ids[f as usize], inherit: false, depth: 0 });
        }
        self.run(plan, &mut |_, _| {});
    }

    /// Applies the top-level augments of every loaded module that target a compiled one.
    fn augments(&mut self) {
        let sh = self.sh;
        let ms = sh.ms;
        let mut pending = Vec::new();
        for &f in &sh.latest {
            let file = &ms.files[f as usize];
            for c in file.children(0) {
                if file.stmts[c as usize].kw == Kw::Augment && self.targets_selected(f, &file.arg(c)) && self.enabled(f, c) {
                    pending.push((f, c));
                }
            }
        }
        // An augment may target what another adds, so repeat until a round applies none. Augments
        // whose target exists when a round starts are compiled in parallel; one whose target
        // appears during the round is applied in its turn, as on one thread.
        loop {
            let targets: Vec<Option<u32>> = pending.iter().map(|&(f, c)| self.resolve(f, &ms.files[f as usize].arg(c))).collect();
            let found = || pending.iter().zip(&targets).filter(|t| t.1.is_some());
            let mut plan = Plan::new(sh, found().map(|(&(f, c), _)| self.weight_in(f, c)).sum());
            for (i, (&(f, c), target)) in pending.iter().zip(&targets).enumerate() {
                match *target {
                    Some(target) => {
                        let slot = plan.slot(target);
                        let job = self.augment_job(f, c, target, slot);
                        self.plan(&mut plan, job);
                    }
                    None => plan.steps.push(Step::Augment(i)),
                }
            }
            let mut done: Vec<bool> = targets.iter().map(Option::is_some).collect();
            self.run(plan, &mut |c, i| done[i] = c.augment(pending[i].0, pending[i].1));
            let before = pending.len();
            let mut done = done.into_iter();
            pending.retain(|_| done.next() != Some(true));
            if pending.len() == before {
                break;
            }
        }
        for (f, c) in pending {
            self.missing(f, c, format!("no '{}' to augment", ms.files[f as usize].arg(c)));
        }
    }

    /// Applies one augment. False if its target does not exist, which a later augment may change.
    fn augment(&mut self, file: u32, stmt: u32) -> bool {
        let Some(target) = self.resolve(file, &self.sh.ms.files[file as usize].arg(stmt)) else { return false };
        let job = self.augment_job(file, stmt, target, 0);
        self.job(&job, target);
        true
    }

    /// The contents of an augment as one job on its target.
    fn augment_job(&self, file: u32, stmt: u32, target: u32, slot: u32) -> Job {
        let to = self.sh.ms.files[file as usize].stmts[stmt as usize].end;
        let d = &self.nodes[target as usize];
        Job { file, stmt, from: stmt + 1, to, slot, kind: d.kind, config: d.flags & flag::CONFIG != 0, module: self.sh.module_ids[file as usize], inherit: true, depth: 0 }
    }

    // ---- jobs ----

    /// The cost of compiling a statement, in statements; for a `uses`, the size of its grouping.
    fn weight(&self, file: u32, stmt: u32) -> u32 {
        let ms = self.sh.ms;
        let f = &ms.files[file as usize];
        let st = &f.stmts[stmt as usize];
        match st.kw {
            Kw::Uses => 1 + ms.definition(true, file, stmt, &f.arg(stmt)).map_or(0, |(gf, g)| ms.files[gf as usize].stmts[g as usize].end - g),
            kw if node_kind(kw).is_some() => st.end - stmt,
            _ => 0,
        }
    }

    /// The total weight of a statement's children.
    fn weight_in(&self, file: u32, stmt: u32) -> u64 {
        self.sh.ms.files[file as usize].children(stmt).map(|c| self.weight(file, c) as u64).sum()
    }

    /// Splits a job into the steps of a plan: jobs of the plan's size and, for a larger node
    /// statement, an `Open`, its contents split likewise, and a `Close`.
    fn plan(&mut self, plan: &mut Plan, whole: Job) {
        let ms = self.sh.ms;
        let f = &ms.files[whole.file as usize];
        let job = |plan: &mut Plan, from: u32, to: u32, weight: u32| {
            if weight > 0 {
                plan.steps.push(Step::Job(plan.jobs.len()));
                plan.jobs.push(Job { from, to, ..whole });
            }
        };
        let (mut from, mut weight) = (whole.from, 0u32);
        for c in f.range(whole.from, whole.to) {
            let st = &f.stmts[c as usize];
            let size = self.weight(whole.file, c);
            match node_kind(st.kw) {
                Some(kind) if size > plan.job && whole.depth < MAX_DEPTH && self.enabled(whole.file, c) => {
                    job(plan, from, c, weight);
                    let slot = plan.slot(NONE);
                    plan.steps.push(Step::Open { at: whole, stmt: c, kind, slot });
                    let config = config_in(f, c, kind, whole.config);
                    self.plan(plan, Job { stmt: c, from: c + 1, to: st.end, slot, kind, config, inherit: false, depth: whole.depth + 1, ..whole });
                    plan.steps.push(Step::Close { file: whole.file, slot });
                    (from, weight) = (st.end, 0);
                }
                _ => {
                    weight = weight.saturating_add(size);
                    if weight >= plan.job {
                        job(plan, from, st.end, weight);
                        (from, weight) = (st.end, 0);
                    }
                }
            }
        }
        job(plan, from, whole.to, weight);
    }

    /// Runs `what` in the context of a job: its depth, and what its nodes inherit.
    fn at<T>(&mut self, job: &Job, what: impl FnOnce(&mut Self, Env) -> T) -> T {
        let mark = self.inherited.len();
        let inherit = if job.inherit { self.inherit(job.file, job.stmt, (0, 0)) } else { (0, 0) };
        let depth = std::mem::replace(&mut self.depth, job.depth);
        let done = what(self, Env { module: job.module, config: job.config, inherit });
        self.depth = depth;
        self.inherited.truncate(mark);
        done
    }

    /// Compiles a job into `parent`.
    fn job(&mut self, job: &Job, parent: u32) {
        let ms = self.sh.ms;
        self.at(job, |c, env| {
            for stmt in ms.files[job.file as usize].range(job.from, job.to) {
                c.child(job.file, stmt, parent, env);
            }
        });
    }

    fn marks(&self) -> Marks {
        let at = |len: usize| len as u32;
        Marks { nodes: at(self.nodes.len()), keys: at(self.keys.len()), defaults: at(self.defaults.len()), others: at(self.others.len()), diags: at(self.diags.len()) }
    }

    /// Compiles the jobs of a plan on all threads. Returns each thread's part and, for each job,
    /// its part and the marks before and after it. The first node of a job's range is a stub for
    /// the parent, which the thread does not have.
    fn work(&self, plan: &Plan) -> (Vec<Part<'a>>, Vec<(usize, Marks, Marks)>) {
        let sh = self.sh;
        sh.made.store(self.nodes.len(), Ordering::Relaxed);
        let next = AtomicUsize::new(0);
        let worker = || {
            let mut c = Compiler { worker: true, check: BATCH, ..Compiler::new(sh) };
            let mut made = Vec::new();
            loop {
                let j = next.fetch_add(1, Ordering::Relaxed);
                let Some(job) = plan.jobs.get(j).filter(|_| !sh.full()) else { break };
                let from = c.marks();
                c.job_diags = c.diags.len();
                // The stub is no node of the schema, and is not counted.
                c.check += 1;
                let parent = c.push(NodeData { flags: if job.config { flag::CONFIG } else { 0 }, ..NodeData::new(job.kind, NONE, job.module) });
                c.job(job, parent);
                made.push((j, from, c.marks()));
            }
            (c, made)
        };
        let done = thread::scope(|scope| {
            let others: Vec<_> = (1..sh.threads().min(plan.jobs.len())).map(|_| scope.spawn(worker)).collect();
            let mut done = vec![worker()];
            done.extend(others.into_iter().map(|other| other.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic))));
            done
        });
        let mut jobs = vec![(0, Marks::default(), Marks::default()); plan.jobs.len()];
        let mut parts = Vec::new();
        for (c, made) in done {
            for (j, from, to) in made {
                jobs[j] = (parts.len(), from, to);
            }
            parts.push(Part { c, text: 0, types: 0, taken: false });
        }
        (parts, jobs)
    }

    /// Moves the text, patterns and types of a part into this compiler, so that its nodes can be
    /// spliced in.
    fn take(&mut self, part: &mut Part) {
        part.text = u32::try_from(self.text.len()).unwrap_or(NONE);
        part.types = self.types.len() as u32;
        part.taken = true;
        self.removed |= part.c.removed;
        let (text, types) = (part.text, part.types);
        self.text.push_str(&part.c.text);
        // Patterns are deduplicated across parts, so that each regex is compiled once.
        let mut patterns = Vec::with_capacity(part.c.patterns.len());
        for p in &part.c.patterns {
            let src = self.intern(text_of(&part.c.text, p.src));
            patterns.push(self.pattern(src, p.invert));
        }
        self.types.extend(std::mem::take(&mut part.c.types).into_iter().map(|mut t| {
            for s in [&mut t.name, &mut t.path, &mut t.default, &mut t.units].into_iter().chain(&mut t.names) {
                *s = moved(*s, text);
            }
            for p in &mut t.patterns {
                *p = patterns[*p as usize];
            }
            for m in &mut t.members {
                *m += types;
            }
            t
        }));
    }

    /// Moves the nodes a job made (`from..to` in its part) under `parent`, renumbering them.
    fn splice(&mut self, part: &mut Part, from: Marks, to: Marks, parent: u32) {
        if !part.taken {
            self.take(part);
        }
        let c = &part.c;
        let (text, types) = (part.text, part.types);
        let (stub, first) = (from.nodes, from.nodes + 1);
        let at = self.marks();
        let node = |n: u32| match n {
            NONE => NONE,
            n if n == stub => parent,
            n => n - first + at.nodes,
        };
        let within = |s: Span, from: u32, at: u32| if s.1 == 0 { (0, 0) } else { (s.0 - from + at, s.1) };
        self.nodes.extend(c.nodes[first as usize..to.nodes as usize].iter().map(|d| NodeData {
            name: moved(d.name, text),
            desc: moved(d.desc, text),
            units: moved(d.units, text),
            parent: node(d.parent),
            ty: if d.ty == NONE { NONE } else { d.ty + types },
            keys: within(d.keys, from.keys, at.keys),
            defaults: within(d.defaults, from.defaults, at.defaults),
            others: within(d.others, from.others, at.others),
            ..*d
        }));
        self.links.extend(c.links[first as usize..to.nodes as usize].iter().map(|l| Links { first: node(l.first), last: node(l.last), next: node(l.next) }));
        self.keys.extend(c.keys[from.keys as usize..to.keys as usize].iter().map(|&k| node(k)));
        self.defaults.extend(c.defaults[from.defaults as usize..to.defaults as usize].iter().map(|&s| moved(s, text)));
        self.others.extend(c.others[from.others as usize..to.others as usize].iter().map(|&(keyword, arg)| (moved(keyword, text), moved(arg, text))));
        let top = &c.links[stub as usize];
        if top.first != NONE {
            self.link(parent, node(top.first), node(top.last));
        }
        for (file, stmt, message) in &c.diags[from.diags as usize..to.diags as usize] {
            self.diag(*file, *stmt, message.clone());
        }
        if self.nodes.len() > self.sh.max_nodes {
            self.sh.full.store(true, Ordering::Relaxed);
        }
    }

    /// Executes a plan. `augment` handles each `Step::Augment`.
    fn run(&mut self, plan: Plan, augment: &mut dyn FnMut(&mut Self, usize)) {
        let (mut parts, made) = if plan.parallel && plan.jobs.len() > 1 { self.work(&plan) } else { (Vec::new(), Vec::new()) };
        let nodes = parts.iter().map(|p| p.c.nodes.len()).sum();
        self.nodes.reserve(nodes);
        self.links.reserve(nodes);
        // Room for the text of the parts, plus what the steps that are not jobs add.
        let text: usize = parts.iter().map(|p| p.c.text.len()).sum();
        self.text.reserve(text + text / 8);
        let Plan { steps, jobs, mut slots, .. } = plan;
        for step in steps {
            // Threads that found the schema full left jobs undone.
            if self.sh.full() {
                return;
            }
            match step {
                Step::Open { at, stmt, kind, slot } => {
                    let parent = slots[at.slot as usize].0;
                    if parent != NONE {
                        if let Some((node, _, key)) = self.at(&at, |c, env| c.open(at.file, stmt, kind, parent, env)) {
                            slots[slot as usize] = (node, key);
                        }
                    }
                }
                Step::Job(j) => match (slots[jobs[j].slot as usize].0, made.get(j)) {
                    (NONE, _) => {}
                    (parent, Some(&(part, from, to))) => self.splice(&mut parts[part], from, to, parent),
                    (parent, None) => self.job(&jobs[j], parent),
                },
                Step::Close { file, slot } => {
                    let (node, key) = slots[slot as usize];
                    if node != NONE {
                        self.close(file, node, key);
                    }
                }
                Step::Augment(i) => augment(self, i),
            }
        }
    }

    /// The node an absolute schema path in `file` names: each step is a child in the module its
    /// prefix names.
    fn resolve(&self, file: u32, path: &str) -> Option<u32> {
        let ms = self.sh.ms;
        let mut target = ROOT;
        for step in steps(path) {
            let (prefix, name) = split(step);
            let main = ms.module_of(file, prefix)?;
            target = self.find(target, name, Some(self.sh.module_ids[main as usize]), 0)?;
        }
        (target != ROOT).then_some(target)
    }

    // ---- deviations ----

    /// Applies the deviations of every loaded module to the compiled nodes (RFC 7950, 7.20.3). Runs
    /// after the augments, as a deviation may target a node that an augment adds.
    fn deviations(&mut self) {
        let ms = self.sh.ms;
        for &f in &self.sh.latest {
            let file = &ms.files[f as usize];
            for c in file.children(0) {
                if file.stmts[c as usize].kw != Kw::Deviation {
                    continue;
                }
                let path = file.arg(c);
                if !self.targets_selected(f, &path) {
                    continue;
                }
                let Some(target) = self.resolve(f, &path) else {
                    self.missing(f, c, format!("no '{path}' to deviate from"));
                    continue;
                };
                for d in file.children(c) {
                    if file.stmts[d as usize].kw == Kw::Deviate {
                        self.deviate(f, d, target);
                    }
                }
            }
        }
    }

    fn deviate(&mut self, file: u32, stmt: u32, target: u32) {
        let ms = self.sh.ms;
        let f = &ms.files[file as usize];
        let how = f.arg(stmt);
        if how == "not-supported" {
            self.unlink(target);
            return;
        }
        let delete = how == "delete";
        let t = target as usize;
        for c in f.children(stmt) {
            match f.stmts[c as usize].kw {
                Kw::Type => {
                    let ty = self.type_of(file, c);
                    self.nodes[t].ty = ty;
                }
                Kw::Default => {
                    let value = self.arg(file, c);
                    let mut all = span(&self.defaults, self.nodes[t].defaults).to_vec();
                    match &*how {
                        "delete" => all.retain(|&d| !self.same(d, value)),
                        "replace" => all = vec![value],
                        _ => all.push(value),
                    }
                    self.nodes[t].defaults = (self.defaults.len() as u32, all.len() as u32);
                    self.defaults.extend(all);
                }
                Kw::Config => self.set_config(target, f.arg(c) == "true"),
                Kw::Mandatory => {
                    if f.arg(c) == "true" && !delete {
                        self.nodes[t].flags |= flag::MANDATORY;
                    } else {
                        self.nodes[t].flags &= !flag::MANDATORY;
                    }
                }
                Kw::Units => {
                    let units = if delete { Str::NONE } else { self.arg(file, c) };
                    self.nodes[t].units = units;
                }
                Kw::Must | Kw::Unique | Kw::MinElements | Kw::MaxElements | Kw::Ext => {
                    let other = self.other(file, c);
                    if delete {
                        let left = span(&self.others, self.nodes[t].others).iter().copied().filter(|&o| !(self.same(o.0, other.0) && self.same(o.1, other.1))).collect();
                        self.set_others(target, left);
                    } else {
                        self.add_others(target, &[other]);
                    }
                }
                _ => {}
            }
        }
    }

    /// Unlinks a node from its parent, and with it its subtree.
    fn unlink(&mut self, node: u32) {
        let parent = self.nodes[node as usize].parent;
        if parent == NONE {
            return;
        }
        let (mut before, mut c) = (NONE, self.links[parent as usize].first);
        while c != NONE && c != node {
            before = c;
            c = self.links[c as usize].next;
        }
        if c == NONE {
            return; // already unlinked
        }
        let next = self.links[node as usize].next;
        if before == NONE {
            self.links[parent as usize].first = next;
        } else {
            self.links[before as usize].next = next;
        }
        if self.links[parent as usize].last == node {
            self.links[parent as usize].last = before;
        }
        self.removed = true;
    }

    /// Drops the unreachable nodes, keeping the order of the rest.
    fn compact(&mut self) {
        let mut new_id = vec![NONE; self.nodes.len()];
        let mut todo = vec![ROOT];
        while let Some(n) = todo.pop() {
            new_id[n as usize] = 0;
            let mut c = self.links[n as usize].first;
            while c != NONE {
                todo.push(c);
                c = self.links[c as usize].next;
            }
        }
        for (count, id) in new_id.iter_mut().filter(|id| **id != NONE).enumerate() {
            *id = count as u32;
        }
        let renumber = |id: u32| if id == NONE { NONE } else { new_id[id as usize] };
        let (nodes, links, keys) = (std::mem::take(&mut self.nodes), std::mem::take(&mut self.links), std::mem::take(&mut self.keys));
        for (old, (mut d, l)) in nodes.into_iter().zip(links).enumerate() {
            if new_id[old] == NONE {
                continue;
            }
            d.parent = renumber(d.parent);
            let first = self.keys.len();
            self.keys.extend(span(&keys, d.keys).iter().map(|&k| renumber(k)).filter(|&k| k != NONE));
            d.keys = (first as u32, (self.keys.len() - first) as u32);
            self.nodes.push(d);
            self.links.push(Links { first: renumber(l.first), last: renumber(l.last), next: renumber(l.next) });
        }
    }

    // ---- types ----

    /// The identities an identityref accepts: those derived from every one of its bases, sorted.
    fn identities(&mut self, file: u32, bases: &[u32]) -> Vec<Str> {
        let sh = self.sh;
        let ids = &sh.identities;
        let mut all: Option<Vec<Str>> = None;
        for &b in bases {
            let mut names = Vec::new();
            let name = sh.ms.files[file as usize].arg(b);
            let (prefix, local) = split(&name);
            let base = sh.ms.module_of(file, prefix).and_then(|module| ids.ids.get(&(sh.canon[module as usize], Cow::Borrowed(local))));
            if let Some(&base) = base {
                let mut seen: HashSet<u32, BuildHasherDefault<Fx>> = HashSet::default();
                let mut todo = ids.derived[base as usize].clone();
                while let Some(id) = todo.pop() {
                    if seen.insert(id) {
                        names.push(self.intern(&ids.names[id as usize]));
                        todo.extend(&ids.derived[id as usize]);
                    }
                }
            } else {
                self.missing(file, b, format!("unknown identity '{name}'"));
            }
            all = Some(match all {
                None => names,
                Some(so_far) => so_far.into_iter().filter(|n| names.contains(n)).collect(),
            });
        }
        let mut names = all.unwrap_or_default();
        names.sort_by_key(|&n| text_of(&self.text, n));
        names.dedup();
        names
    }

    fn pattern(&mut self, src: Str, invert: bool) -> u32 {
        if let Some(&id) = self.pattern_ids.get(&(src, invert)) {
            return id;
        }
        let id = self.patterns.len() as u32;
        self.patterns.push(Pattern::new(src, invert));
        self.pattern_ids.insert((src, invert), id);
        id
    }

    fn intern_type(&mut self, t: TypeData) -> u32 {
        let mut hasher = Fx::default();
        t.hash(&mut hasher);
        // On a hash collision only the first type is deduplicated; the other is stored again on
        // every use, which costs only space.
        let known = *self.type_ids.entry(hasher.finish()).or_insert(self.types.len() as u32);
        if self.types.get(known as usize) == Some(&t) {
            return known;
        }
        self.types.push(t);
        self.types.len() as u32 - 1
    }

    /// A plain string, standing in for a type that cannot be resolved.
    fn any_type(&mut self) -> u32 {
        let name = self.intern("string");
        self.intern_type(TypeData::new(name, BaseType::String))
    }

    /// The type of a `type` statement.
    fn type_of(&mut self, file: u32, stmt: u32) -> u32 {
        let shared = !self.expanding.is_empty();
        if shared {
            if let Some(&known) = self.type_stmts.get(&(file, stmt)) {
                return known;
            }
        }
        let id = if self.nesting >= MAX_NESTING {
            self.diag(file, stmt, "type nested too deeply".to_string());
            self.any_type()
        } else {
            self.nesting += 1;
            let id = self.build_type(file, stmt);
            self.nesting -= 1;
            id
        };
        if shared {
            self.type_stmts.insert((file, stmt), id);
        }
        id
    }

    fn build_type(&mut self, file: u32, stmt: u32) -> u32 {
        let ms = self.sh.ms;
        let f = &ms.files[file as usize];
        let name = f.arg(stmt);
        let (prefix, local) = split(&name);
        let builtin = if prefix.is_none() { BaseType::from_name(local) } else { None };
        // Most types have no restrictions: `type boolean;`, `type my:name;`.
        let bare = f.stmts[stmt as usize].end == stmt + 1;
        // `typedef` is the type being restricted, unless that is a built-in one.
        let (mut t, typedef) = match builtin {
            Some(base) => {
                if bare && self.builtins[base as usize] != NONE {
                    return self.builtins[base as usize];
                }
                let mut t = TypeData::new(self.intern(local), base);
                t.range.extend(base.int_range());
                if bare {
                    let id = self.intern_type(t);
                    self.builtins[base as usize] = id;
                    return id;
                }
                (t, NONE)
            }
            None => match ms.definition(false, file, stmt, &name) {
                Some((tf, ts)) => {
                    let id = self.typedef(tf, ts);
                    if bare {
                        return id;
                    }
                    (self.types[id as usize].clone(), id)
                }
                None => {
                    self.diag(file, stmt, format!("unknown type '{name}'"));
                    (TypeData::new(self.intern(local), BaseType::String), NONE)
                }
            },
        };

        if let Some(fd) = f.find(stmt, Kw::FractionDigits) {
            // 18 is YANG's maximum, and the most the arithmetic can hold.
            t.fraction_digits = f.arg(fd).trim().parse::<u8>().unwrap_or(0).min(18);
        }
        let mut narrowed = false;
        let (mut names, mut values, mut bases) = (Vec::new(), Vec::new(), Vec::new());
        // The highest enum value or bit position so far.
        let mut highest: Option<i64> = None;
        for c in f.children(stmt) {
            let kw = f.stmts[c as usize].kw;
            match kw {
                Kw::Range | Kw::Length => {
                    let arg = f.arg(c);
                    let decimal = kw == Kw::Range && t.base == BaseType::Decimal64;
                    let fraction_digits = t.fraction_digits;
                    let number = |s: &str| if decimal { parse_decimal(s, fraction_digits) } else { s.parse::<i128>().ok() };
                    // `Some(false)` if the restriction is not within the type it restricts, as it
                    // has to be.
                    let parsed = if kw == Kw::Range {
                        let limits = match (t.range.first(), t.range.last()) {
                            (Some(low), Some(high)) => (low.0, high.1),
                            _ => (i64::MIN as i128, i64::MAX as i128),
                        };
                        parse_ranges(&arg, limits, number).map(|r| {
                            let old = std::mem::replace(&mut t.range, r);
                            within(&t.range, &old)
                        })
                    } else {
                        let limits = match (t.length.first(), t.length.last()) {
                            (Some(low), Some(high)) => (low.0 as i128, high.1 as i128),
                            _ => (0, u64::MAX as i128),
                        };
                        let length = |n: i128| n.clamp(0, u64::MAX as i128) as u64;
                        let read = parse_ranges(&arg, limits, number).map(|r| r.into_iter().map(|(a, b)| (length(a), length(b))).collect::<Vec<_>>());
                        read.map(|r| {
                            let old = std::mem::replace(&mut t.length, r);
                            within(&t.length, &old)
                        })
                    };
                    match parsed {
                        Some(true) => narrowed = true,
                        Some(false) => {
                            narrowed = true;
                            self.diag(file, c, format!("'{arg}' is not within what the type takes"));
                        }
                        None => self.diag(file, c, format!("cannot read '{arg}'")),
                    }
                }
                Kw::Pattern => {
                    let invert = f.children(c).any(|m| f.stmts[m as usize].kw == Kw::Modifier && f.arg(m) == "invert-match");
                    let src = self.arg(file, c);
                    let id = self.pattern(src, invert);
                    // A typedef may repeat a pattern of the type it restricts.
                    if !t.patterns.contains(&id) {
                        t.patterns.push(id);
                    }
                    narrowed = true;
                }
                Kw::Enum | Kw::Bit => {
                    let name = self.arg(file, c);
                    let said = f.find(c, Kw::Value).or_else(|| f.find(c, Kw::Position));
                    let said = said.and_then(|v| f.arg(v).trim().parse::<i64>().ok());
                    // An enum that restricts an enumeration keeps its value there, and must be one
                    // of it.
                    let at = t.names.iter().position(|&n| n == name);
                    if at.is_none() && !t.names.is_empty() {
                        self.diag(file, c, format!("'{}' is not in the type that is narrowed", f.arg(c)));
                    }
                    let had = at.and_then(|i| t.values.get(i).copied());
                    // Unsaid, it is one more than the highest before it (RFC 7950, 9.6.4.2).
                    let value = said.or(had).unwrap_or(highest.map_or(0, |h| h.saturating_add(1)));
                    highest = Some(highest.map_or(value, |h| h.max(value)));
                    // A disabled enum still advances the implicit value of the next.
                    if self.enabled(file, c) {
                        names.push(name);
                        values.push(value);
                    }
                }
                Kw::Path => t.path = self.intern(&leafref_path(ms, file, c)),
                Kw::Base => bases.push(c),
                Kw::Type => {
                    let member = self.type_of(file, c);
                    // A union in a union gives its types in its place, and a type is kept once:
                    // checking a value then never nests.
                    let inner = &self.types[member as usize];
                    let added = if inner.base == BaseType::Union { &inner.members[..] } else { std::slice::from_ref(&member) };
                    for &m in added {
                        if t.members.len() <= MAX_UNION && !t.members.contains(&m) {
                            t.members.push(m);
                        }
                    }
                }
                _ => {}
            }
        }
        if t.members.len() > MAX_UNION {
            self.diag(file, stmt, format!("a union of more than {MAX_UNION} types"));
            return self.any_type();
        }
        if !names.is_empty() {
            t.names = names;
            t.values = values;
            narrowed = true;
        }
        if !bases.is_empty() {
            t.names = self.identities(file, &bases);
        }
        // An unrestricted typedef is reused as it is.
        if typedef != NONE && !narrowed {
            return typedef;
        }
        self.intern_type(t)
    }

    /// The type a `typedef` statement defines.
    fn typedef(&mut self, file: u32, stmt: u32) -> u32 {
        let key = (file, stmt);
        let settled = |c: &Self| c.typedefs.get(&key).copied().filter(|&id| id != NONE);
        match self.typedefs.get(&key).copied() {
            // It is being resolved further up, so is made of itself: `deepest_first` settles it.
            Some(NONE) => {
                self.deepest_first(file, stmt);
                return settled(self).unwrap_or_else(|| self.any_type());
            }
            Some(done) => return done,
            None => {}
        }
        self.typedefs.insert(key, NONE);
        if self.chain >= MAX_CHAIN {
            self.deepest_first(file, stmt);
            if let Some(id) = settled(self) {
                return id;
            }
        }
        let ms = self.sh.ms;
        let f = &ms.files[file as usize];
        // A typedef is the same wherever it is used: nesting is counted from its own `type`.
        let (nesting, cycles) = (std::mem::take(&mut self.nesting), self.cycles);
        self.chain += 1;
        let mut t = match f.find(stmt, Kw::Type) {
            Some(ty) => {
                let id = self.type_of(file, ty);
                self.types[id as usize].clone()
            }
            None => TypeData::new(Str::NONE, BaseType::String),
        };
        self.chain -= 1;
        self.nesting = nesting;
        // A cycle was found meanwhile, perhaps with this typedef in it.
        if self.cycles != cycles {
            if let Some(id) = settled(self) {
                return id;
            }
        }
        t.name = self.arg(file, stmt);
        if let Some(d) = f.find(stmt, Kw::Default) {
            t.default = self.arg(file, d);
        }
        if let Some(u) = f.find(stmt, Kw::Units) {
            t.units = self.arg(file, u);
        }
        let id = self.intern_type(t);
        self.typedefs.insert(key, id);
        id
    }

    /// Resolves the typedefs that a typedef is made of, the deepest first and without recursion: a
    /// chain of typedefs can be longer than the stack is deep. Typedefs made of each other (found
    /// as in Tarjan's algorithm) are reported and become plain strings, whichever was met first.
    fn deepest_first(&mut self, file: u32, stmt: u32) {
        /// A typedef whose `type` statements are being read.
        struct Reading {
            key: (u32, u32),
            /// Its number, and the lowest number that it reaches.
            number: u32,
            low: u32,
            /// Its own `type` statement, the next statement to read, and where they end.
            top: u32,
            at: u32,
            end: u32,
            /// Whether it names itself.
            looped: bool,
        }
        let ms = self.sh.ms;
        let reading = |key: (u32, u32), number: u32| {
            let f = &ms.files[key.0 as usize];
            let (top, end) = f.find(key.1, Kw::Type).map_or((0, 0), |ty| (ty, f.stmts[ty as usize].end));
            Reading { key, number, low: number, top, at: top, end, looped: false }
        };
        let mut numbers: Map<(u32, u32), u32> = Map::default();
        numbers.insert((file, stmt), 0);
        // The typedefs numbered whose cycle is not complete, and by number whether one is among them.
        let (mut open, mut is_open) = (vec![(file, stmt)], vec![true]);
        let mut path = vec![reading((file, stmt), 0)];
        while let Some(top) = path.last_mut() {
            // The next typedef that it names, as `build_type` would come to it: only a `type` in a
            // `type` is compiled, and none nested too deeply.
            let f = &ms.files[top.key.0 as usize];
            let mut named = None;
            while top.at < top.end && named.is_none() {
                let s = top.at;
                let Some(st) = f.stmts.get(s as usize) else { break };
                let (mut level, mut up) = (0, s);
                while up != top.top && level < MAX_NESTING {
                    up = f.stmts.get(up as usize).map_or(top.top, |st| st.parent);
                    level += 1;
                }
                if st.kw != Kw::Type || level >= MAX_NESTING {
                    top.at = st.end.max(s + 1);
                    continue;
                }
                top.at = s + 1;
                let name = f.arg(s);
                let (prefix, local) = split(&name);
                if prefix.is_some() || BaseType::from_name(local).is_none() {
                    named = ms.definition(false, top.key.0, s, &name);
                }
            }
            match named {
                Some(dep) if self.typedefs.get(&dep).is_some_and(|&id| id != NONE) => {}
                Some(dep) => match numbers.get(&dep) {
                    Some(&number) if is_open[number as usize] => {
                        top.low = top.low.min(number);
                        top.looped |= dep == top.key;
                    }
                    Some(_) => {}
                    None => {
                        let number = numbers.len() as u32;
                        numbers.insert(dep, number);
                        open.push(dep);
                        is_open.push(true);
                        path.push(reading(dep, number));
                    }
                },
                None => {
                    let Some(done) = path.pop() else { break };
                    if let Some(above) = path.last_mut() {
                        above.low = above.low.min(done.low);
                    }
                    if done.low != done.number {
                        continue;
                    }
                    // What was numbered from it on reaches no further back: that is its cycle, or
                    // it alone.
                    let mut cycle = open.split_off(open.iter().rposition(|&key| key == done.key).unwrap_or(0));
                    for number in cycle.iter().filter_map(|key| numbers.get(key)) {
                        is_open[*number as usize] = false;
                    }
                    if cycle.len() > 1 || done.looped {
                        cycle.sort_unstable();
                        for (file, stmt) in cycle {
                            self.diag(file, stmt, "typedef is defined by itself".to_string());
                            let name = self.arg(file, stmt);
                            let plain = self.intern_type(TypeData::new(name, BaseType::String));
                            self.typedefs.insert((file, stmt), plain);
                        }
                        self.cycles += 1;
                    } else if !self.typedefs.contains_key(&done.key) {
                        // All it is made of is resolved. One being resolved further up is left to that.
                        self.typedef(done.key.0, done.key.1);
                    }
                }
            }
        }
    }

    // ---- the result ----

    fn finish(mut self) -> Schema {
        let ms = self.sh.ms;
        let mut diags = Vec::new();
        if self.sh.full() {
            // How much was made before the limit depends on the threads: all of it goes.
            let root = self.nodes[ROOT as usize];
            let sh = self.sh;
            self = Compiler::new(sh);
            self.push(root);
            let message = format!("more than {} nodes: nothing is compiled", sh.max_nodes);
            diags.push(Diagnostic { file: String::new(), line: 1, col: 1, message });
        }
        if self.removed {
            self.compact();
        }
        let modules: Vec<(Str, Str)> = self.sh.mains.iter().map(|&main| &ms.info[main as usize]).map(|info| (self.intern(&info.name), self.intern(&info.namespace))).collect();
        for (file, stmt, message) in std::mem::take(&mut self.diags) {
            let f = &ms.files[file as usize];
            // ponytail: `line_col` scans from the start of the file for each diagnostic, which is
            // fine for the few a real model has. A line index in `File` if a profile ever shows it.
            let (line, col) = f.line_col(f.offset(stmt));
            diags.push(Diagnostic { file: f.path.clone(), line, col, message });
        }
        let count = self.nodes.len();
        let mut kids = Vec::with_capacity(count);
        for id in 0..count {
            let first = kids.len();
            let mut c = self.links[id].first;
            while c != NONE {
                kids.push(c);
                c = self.links[c as usize].next;
            }
            self.nodes[id].kids = (first as u32, (kids.len() - first) as u32);
        }

        // The remaining passes are per node, so a large schema uses all threads.
        let threads = if count < 2 * SPREAD { 1 } else { self.sh.threads() };
        // Data children: the descendants through choices and cases, sorted by name. For a range of
        // nodes: the children, the name key of each, and how many each node has.
        let (nodes, text) = (&self.nodes, &self.text);
        let name = |id: u32| text_of(text, nodes[id as usize].name);
        let found = spread(threads, count, |stretch| {
            let (mut data, mut data_keys, mut counts, mut twice) = (Vec::new(), Vec::new(), Vec::with_capacity(stretch.len()), Vec::new());
            let (mut found, mut todo): (Vec<(u64, u32)>, Vec<u32>) = (Vec::new(), Vec::new());
            for id in stretch {
                found.clear();
                if nodes[id].kids.1 != 0 {
                    todo.push(id as u32);
                }
                while let Some(n) = todo.pop() {
                    for &c in span(&kids, nodes[n as usize].kids) {
                        let kind = nodes[c as usize].kind;
                        if kind.is_data() {
                            found.push((name_key(name(c)), c));
                        } else if matches!(kind, NodeKind::Choice | NodeKind::Case) {
                            todo.push(c);
                        }
                    }
                }
                // The key sorts like the name, and settles most comparisons without reading text.
                found.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| name(a.1).cmp(name(b.1))));
                // A module may define a child name once per node (RFC 7950, 6.2.1). The children of
                // one name are next to each other.
                for i in 1..found.len() {
                    let named_alike = |j: &usize| found[*j].0 == found[i].0 && name(found[*j].1) == name(found[i].1);
                    if (0..i).rev().take_while(named_alike).any(|j| nodes[found[j].1 as usize].module == nodes[found[i].1 as usize].module) {
                        twice.push(found[i].1);
                    }
                }
                data_keys.extend(found.iter().map(|f| f.0));
                data.extend(found.iter().map(|f| f.1));
                counts.push(found.len() as u32);
            }
            (data, data_keys, counts, twice)
        });
        let (mut data, mut data_keys) = (Vec::with_capacity(count), Vec::with_capacity(count));
        let mut wrong: Vec<(u32, String)> = Vec::new();
        let mut id = 0;
        for (stretch, stretch_keys, counts, twice) in found {
            wrong.extend(twice.into_iter().map(|c| (c, format!("'{}' is defined more than once", text_of(&self.text, self.nodes[c as usize].name)))));
            let mut at = data.len() as u32;
            data.extend(stretch);
            data_keys.extend(stretch_keys);
            for n in counts {
                self.nodes[id].data = if n == 0 { (0, 0) } else { (at, n) };
                at += n;
                id += 1;
            }
        }

        self.text.shrink_to_fit();
        self.nodes.shrink_to_fit();
        self.keys.shrink_to_fit();
        self.others.shrink_to_fit();
        self.types.shrink_to_fit();
        self.patterns.shrink_to_fit();
        let mut schema = Schema {
            nodes: self.nodes,
            kids,
            data,
            data_keys,
            keys: self.keys,
            defaults: self.defaults,
            others: self.others,
            files: ms.files.iter().map(|f| f.path.clone()).collect(),
            types: self.types,
            patterns: self.patterns,
            text: self.text,
            modules,
            diags,
        };
        // For a range of nodes: the target of each leafref, what leaves have of their types, and
        // the faults found.
        let sh = self.sh;
        let checked = spread(threads, count, |stretch| {
            let (mut typed, mut more) = (Vec::new(), Vec::new());
            let target = |id| schema.node(id as u32).map_or(NONE, |node| settle(&schema, sh, node, &mut typed, &mut more));
            (stretch.map(target).collect::<Vec<u32>>(), typed, more)
        });
        let mut id = 0;
        for (targets, typed, more) in checked {
            for target in targets {
                schema.nodes[id].leafref = target;
                id += 1;
            }
            for (leaf, units, default) in typed {
                let d = &mut schema.nodes[leaf as usize];
                if !units.is_none() {
                    d.units = units;
                }
                if !default.is_none() {
                    d.defaults = (schema.defaults.len() as u32, 1);
                    schema.defaults.push(default);
                }
            }
            wrong.extend(more);
        }
        schema.defaults.shrink_to_fit();
        // A fault in a grouping shows at every node expanded from it: report it once.
        let mut seen = HashSet::new();
        for (node, message) in wrong {
            let (file, at) = schema.nodes[node as usize].source;
            let Some(f) = ms.files.get(file as usize) else { continue };
            if schema.diags.len() < MAX_DIAGNOSTICS && seen.insert((file, at, message.clone())) {
                let (line, col) = f.line_col(at);
                schema.diags.push(Diagnostic { file: f.path.clone(), line, col, message });
            }
        }
        schema
    }
}

/// Whether every `new` range lies within one of the `old`; no `old` ranges means unrestricted.
fn within<T: PartialOrd>(new: &[(T, T)], old: &[(T, T)]) -> bool {
    old.is_empty() || new.iter().all(|n| old.iter().any(|o| o.0 <= n.0 && n.1 <= o.1))
}

/// The last pass over a node of a finished schema. Returns the leaf its leafref points to (`NONE`
/// if none), pushes the units and default that a leaf has of its type to `typed` (`Str::NONE` for
/// what it has of its own), and what breaks RFC 7950 to `out` as (node, message).
fn settle(schema: &Schema, sh: &Shared, node: Node, typed: &mut Vec<(u32, Str, Str)>, out: &mut Vec<(u32, String)>) -> u32 {
    let d = &schema.nodes[node.id() as usize];
    match d.kind {
        NodeKind::List => {
            let keys = span(&schema.keys, d.keys);
            if keys.is_empty() && d.flags & flag::CONFIG != 0 {
                out.push((node.id(), "a list of configuration has no key".to_string()));
            }
            for &key in keys.iter().filter(|&&key| schema.nodes[key as usize].kind != NodeKind::Leaf) {
                out.push((key, format!("'{}' is a key and not a leaf", text_of(&schema.text, schema.nodes[key as usize].name))));
            }
            NONE
        }
        NodeKind::Leaf | NodeKind::LeafList => {
            let Some(ty) = node.ty() else {
                out.push((node.id(), "a leaf has no type".to_string()));
                return NONE;
            };
            let target = leafref_target(schema.root(), node).unwrap_or(NONE);
            // Not reported when compiling with features, which may have removed the target, nor for
            // a path that starts in a module that is not compiled.
            if target == NONE && ty.base() == BaseType::LeafRef && sh.features.is_none() {
                let path = ty.leafref_path().unwrap_or("");
                let first = steps(path).next().and_then(|step| split(step).0).unwrap_or(node.module());
                if !path.starts_with('/') || sh.ms.by_name.get(first).is_some_and(|&f| sh.selected[f as usize]) {
                    out.push((node.id(), format!("the path '{path}' leads to no leaf")));
                }
            }
            // Taken here, when no refine or deviation can change the leaf any more. A leaf that
            // has to be set has no default.
            let of_type = &schema.types[d.ty as usize];
            let units = if d.units.is_none() { of_type.units } else { Str::NONE };
            let default = if d.defaults.1 == 0 && d.flags & flag::MANDATORY == 0 { of_type.default } else { Str::NONE };
            if !units.is_none() || !default.is_none() {
                typed.push((node.id(), units, default));
            }
            let defaults = span(&schema.defaults, d.defaults).iter().chain((!default.is_none()).then_some(&default));
            if d.defaults.1 != 0 || !default.is_none() {
                // Defaults are checked against the type at the end of the leafref chain.
                let (mut leaf, mut next) = (node, target);
                for _ in 0..8 {
                    let Some(to) = schema.node(next) else { break };
                    leaf = to;
                    next = leafref_target(schema.root(), leaf).unwrap_or(NONE);
                }
                if let Some(ty) = leaf.ty() {
                    for default in defaults.map(|&s| text_of(&schema.text, s)) {
                        if let Err(why) = ty.validate_default(default) {
                            out.push((node.id(), format!("the default '{default}' is not of the type: {why}")));
                        }
                    }
                }
            }
            target
        }
        _ => NONE,
    }
}

/// The leaf that a leafref's path points to (RFC 7950, 9.9.2). A step is a child in the module it
/// names, or else in the leaf's own module. Predicates select list entries, not schema nodes, and
/// are skipped.
fn leafref_target<'a>(root: Node<'a>, leaf: Node<'a>) -> Option<u32> {
    let ty = leaf.ty().filter(|t| t.base() == BaseType::LeafRef)?;
    let path = ty.leafref_path()?;
    let own = leaf.module();
    let mut n = if path.starts_with('/') { root } else { leaf };
    for step in steps(path) {
        match split(step) {
            (_, "..") => loop {
                // `..` moves up the data tree, past choices and cases. `input` and `output` are not
                // skipped: they are the top of their tree.
                n = n.parent()?;
                if !matches!(n.kind(), NodeKind::Choice | NodeKind::Case) {
                    break;
                }
            },
            (module, name) => n = n.child_of(module.unwrap_or(own), name)?,
        }
    }
    let is_leaf = matches!(n.kind(), NodeKind::Leaf | NodeKind::LeafList);
    (is_leaf && n.id() != leaf.id()).then_some(n.id())
}

#[cfg(test)]
mod tests {
    use super::{Features, Forced};
    use crate::testing::{describe, MODULES};
    use crate::Modules;

    /// The schema one thread makes, checked to be the one several threads make with jobs of
    /// several sizes. With one-statement jobs every node with contents gets an `Open` step of its
    /// own, and any thread may compile what is in it.
    fn schema(ms: &Modules, features: Option<Features>, nodes: Option<usize>) -> String {
        let one = describe(&ms.build(&|_| true, features, Forced { threads: Some(1), nodes, ..Forced::default() }));
        for (threads, job) in [(2, Some(1)), (4, Some(1)), (3, Some(2)), (8, Some(5)), (4, Some(40)), (4, None)] {
            assert_eq!(describe(&ms.build(&|_| true, features, Forced { threads: Some(threads), job, nodes })), one, "{threads} threads, jobs of {job:?}");
        }
        one
    }

    fn module(body: &str) -> String {
        format!("module m {{ yang-version 1.1; namespace \"urn:m\"; prefix m; {body} }}")
    }

    #[test]
    fn threads_make_the_schema_that_one_makes() {
        let ms = Modules::from_sources(MODULES);
        let fast = |_: &str, feature: &str| feature != "fast";
        for features in [None, Some(&fast as Features)] {
            let one = schema(&ms, features, None);
            assert!(one.lines().count() > 70 && one.contains("/system/added/first/extra") && one.contains("/system/added/inner/deepest"), "{one}");
            // A refine with a feature that is off takes its node away, in a thread's part too.
            assert_eq!(one.contains("/system/state/second/tls"), features.is_none(), "{one}");
        }
    }

    #[test]
    fn a_large_schema_is_finished_on_all_threads() {
        // More nodes than one thread indexes, with what the last passes look for: children of one
        // name, leafrefs, defaults.
        let mut body = String::from("typedef level { type uint8 { range \"0..7\"; } default 3; } ");
        for c in 0..4 {
            body.push_str(&format!("container c{c} {{ leaf twice {{ type string; }} leaf twice {{ type level; }} "));
            for l in 0..2500 {
                body.push_str(&format!("leaf interface-{l} {{ type level; }} leaf to-{l} {{ type leafref {{ path \"../interface-{l}\"; }} default {l}; }} "));
            }
            body.push_str("} ");
        }
        let source = module(&body);
        let ms = Modules::from_sources(&[("m.yang", &source)]);
        let one = schema(&ms, None, None);
        let faults: Vec<&str> = one.lines().take_while(|line| line.starts_with("m.yang:")).collect();
        assert_eq!(faults.iter().filter(|line| line.ends_with("is defined more than once")).count(), 4, "{:?}", &faults[..8]);
        // A default from 8 on does not fit; no more are reported than the limit.
        assert_eq!(faults.iter().filter(|line| line.contains("is not of the type")).count(), super::MAX_DIAGNOSTICS - 4);
        assert!(one.lines().count() > 20_000);
    }

    #[test]
    fn a_fault_is_reported_once_and_leaves_room_for_others() {
        // More uses of a faulty grouping than there may be diagnostics, and a fault after them.
        let mut body = String::from("grouping g { uses nowhere; leaf x { type missing; } } ");
        for c in 0..1500 {
            body.push_str(&format!("container c{c} {{ uses g; }} "));
        }
        body.push_str("leaf last { type lost; }");
        let source = module(&body);
        let one = schema(&Modules::from_sources(&[("m.yang", &source)]), None, None);
        let faults: Vec<&str> = one.lines().take_while(|line| line.starts_with("m.yang:")).collect();
        assert_eq!(faults.len(), 3, "{faults:?}");
        assert!(faults[2].ends_with("unknown type 'lost'"), "{faults:?}");
    }

    #[test]
    fn typedefs_are_the_same_whichever_is_met_first() {
        // A chain longer than typedefs may nest, each used where a thread may meet it first.
        let mut body = String::from("typedef t0 { type int8; } ");
        for i in 1..=300 {
            body.push_str(&format!("typedef t{i} {{ type union {{ type t{}; type boolean; }} }} container c{i} {{ leaf l {{ type t{i}; default x; }} }} ", i - 1));
        }
        // Typedefs made of each other, and one that only uses them.
        body.push_str("typedef a { type union { type b; type c; } } typedef b { type a; } typedef c { type b { length 1..2; } default 1; } typedef d { type c; } ");
        for (i, name) in ["c", "d", "b", "a", "c"].iter().enumerate() {
            body.push_str(&format!("container k{i} {{ leaf l {{ type {name}; }} }} "));
        }
        // Types written deeper in one another than is compiled.
        body.push_str(&format!("leaf deep {{ {} type string; {} }}", "type union { ".repeat(40), "} ".repeat(40)));
        // Nodes and types as deep as both go at once, on the stack of a thread.
        body.push_str("typedef u0 { type string; } ");
        for i in 1..=12 {
            body.push_str(&format!("typedef u{i} {{ {} type u{}; {} }} ", "type union { ".repeat(15), i - 1, "} ".repeat(15)));
        }
        let nest: String = (1..super::MAX_DEPTH - 1).map(|i| format!("container n{i} {{ ")).collect();
        body.push_str(&format!("{nest} leaf deepest {{ type u12; }} {}", "} ".repeat(super::MAX_DEPTH as usize - 2)));
        let source = module(&body);
        let one = schema(&Modules::from_sources(&[("m.yang", &source)]), None, None);
        assert!(one.contains("/n198/deepest name=deepest "));
        let faults: Vec<&str> = one.lines().take_while(|line| line.starts_with("m.yang:")).collect();
        assert_eq!(faults.iter().filter(|line| line.ends_with("typedef is defined by itself")).count(), 3, "{faults:?}");
        assert_eq!(faults.iter().filter(|line| line.ends_with("type nested too deeply")).count(), 1, "{faults:?}");
        // The rest is each default `x`, which fits no type of the chain.
        assert_eq!(faults.len(), 4 + 300, "{faults:?}");
    }

    #[test]
    fn a_schema_of_too_many_nodes_is_empty() {
        let ms = Modules::from_sources(MODULES);
        let compiled = |nodes| ms.build(&|_| true, None, Forced { threads: Some(1), nodes: Some(nodes), ..Forced::default() }).len() > 1;
        // The fewest nodes that the modules compile within.
        let enough = (1..1000).find(|&nodes| compiled(nodes)).unwrap();
        assert!(enough > 70);
        assert!(schema(&ms, None, Some(enough)).lines().count() > 70);
        let short = schema(&ms, None, Some(enough - 1));
        assert_eq!(short.lines().collect::<Vec<_>>().len(), 3, "{short}");
        assert!(short.starts_with(&format!(":1:1: more than {} nodes: nothing is compiled\n", enough - 1)), "{short}");

        // Groupings that each use the one before twice: a billion nodes if all were made.
        let mut body = String::from("grouping g0 { leaf x { type string; } } ");
        for i in 1..=30 {
            body.push_str(&format!("grouping g{i} {{ container a {{ uses g{0}; }} container b {{ uses g{0}; }} }} ", i - 1));
        }
        body.push_str("container c { uses g30; } container d { uses g30; }");
        let source = module(&body);
        let bomb = schema(&Modules::from_sources(&[("m.yang", &source)]), None, Some(50_000));
        assert_eq!(bomb.lines().count(), 3, "{bomb}");
    }
}
