//! The compiled schema: a flat, immutable tree. Nodes live in one vector and refer to each other by
//! index; all text is slices of one string.

use crate::modules::split;
use crate::pattern::Pattern;
use crate::types::{Type, TypeData, ValueError};
use crate::{Diagnostic, Str, NONE};

/// The root: an unnamed container holding the top-level nodes of every compiled module.
pub(crate) const ROOT: u32 = 0;

pub(crate) mod flag {
    pub const CONFIG: u8 = 1;
    pub const MANDATORY: u8 = 1 << 1;
    pub const PRESENCE: u8 = 1 << 2;
    pub const KEY: u8 = 1 << 3;
    pub const USER_ORDERED: u8 = 1 << 4;
    /// The node has a `config` statement of its own, so does not follow its parent.
    pub const OWN_CONFIG: u8 = 1 << 5;
    pub const DEPRECATED: u8 = 1 << 6;
    pub const OBSOLETE: u8 = 1 << 7;
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum NodeKind {
    Container,
    List,
    Leaf,
    LeafList,
    Choice,
    Case,
    AnyData,
    AnyXml,
    Rpc,
    Action,
    Notification,
    Input,
    Output,
}

impl NodeKind {
    /// Every kind, in declaration order: the cache stores a kind as its index.
    pub(crate) const ALL: [NodeKind; 13] = [
        NodeKind::Container,
        NodeKind::List,
        NodeKind::Leaf,
        NodeKind::LeafList,
        NodeKind::Choice,
        NodeKind::Case,
        NodeKind::AnyData,
        NodeKind::AnyXml,
        NodeKind::Rpc,
        NodeKind::Action,
        NodeKind::Notification,
        NodeKind::Input,
        NodeKind::Output,
    ];

    /// Whether the kind is part of the data tree. Choices and cases only group; RPCs, actions and
    /// notifications are not data.
    pub fn is_data(self) -> bool {
        matches!(
            self,
            NodeKind::Container | NodeKind::List | NodeKind::Leaf | NodeKind::LeafList | NodeKind::AnyData | NodeKind::AnyXml
        )
    }
}

/// Start and length of a node's entries in one of the schema's index vectors.
pub(crate) type Span = (u32, u32);

#[derive(Clone, Copy, Debug)]
pub(crate) struct NodeData {
    pub name: Str,
    pub desc: Str,
    pub units: Str,
    pub parent: u32,
    pub ty: u32,
    /// The leaf a leafref points to.
    pub leafref: u32,
    pub kids: Span,
    pub data: Span,
    pub keys: Span,
    pub defaults: Span,
    /// Its other statements, as keyword and argument, in `Schema::others`.
    pub others: Span,
    /// The file of its statement, in `Schema::files`, and where in it.
    pub source: (u32, u32),
    pub module: u16,
    pub kind: NodeKind,
    pub flags: u8,
}

impl NodeData {
    pub(crate) fn new(kind: NodeKind, parent: u32, module: u16) -> NodeData {
        NodeData {
            name: Str::NONE,
            desc: Str::NONE,
            units: Str::NONE,
            parent,
            ty: NONE,
            leafref: NONE,
            kids: (0, 0),
            data: (0, 0),
            keys: (0, 0),
            defaults: (0, 0),
            others: (0, 0),
            source: (NONE, 0),
            module,
            kind,
            flags: 0,
        }
    }
}

pub(crate) fn text_of(text: &str, s: Str) -> &str {
    let from = s.off as usize;
    text.get(from..from.saturating_add(s.len as usize)).unwrap_or("")
}

pub(crate) fn span<T>(index: &[T], s: Span) -> &[T] {
    let from = s.0 as usize;
    index.get(from..from.saturating_add(s.1 as usize)).unwrap_or(&[])
}

/// The first eight bytes of a name as a number that sorts like the name. Child lookup compares
/// these before any string.
pub(crate) fn name_key(name: &str) -> u64 {
    // A loop rather than a copy: copying a length unknown at compile time is a memcpy call.
    name.bytes().take(8).enumerate().fold(0, |key, (i, byte)| key | (byte as u64) << (56 - 8 * i))
}

/// The steps of a path such as `/a/b[key='x/y']/c`: split at the slashes outside predicates,
/// predicates removed, empty steps skipped.
pub(crate) fn steps(path: &str) -> impl Iterator<Item = &str> {
    let (mut rest, mut brackets) = (path, 0i32);
    std::iter::from_fn(move || {
        while !rest.is_empty() {
            let bytes = rest.as_bytes();
            let mut end = 0;
            while let Some(at) = memchr::memchr3(b'/', b'[', b']', &bytes[end..]) {
                end += at;
                match bytes[end] {
                    b'[' => brackets += 1,
                    b']' => brackets -= 1,
                    _ if brackets == 0 => break,
                    _ => {}
                }
                end += 1;
            }
            let end = if bytes.get(end) == Some(&b'/') && brackets == 0 { end } else { bytes.len() };
            let step = rest[..end].split('[').next().unwrap_or("").trim();
            rest = rest.get(end + 1..).unwrap_or("");
            if !step.is_empty() {
                return Some(step);
            }
        }
        None
    })
}

/// A compiled schema. Immutable, `Send` and `Sync`.
pub struct Schema {
    pub(crate) nodes: Vec<NodeData>,
    /// Children as defined, choices and cases included.
    pub(crate) kids: Vec<u32>,
    /// The data children of each node, sorted by name; those of one name, which come from different
    /// modules, in definition order.
    pub(crate) data: Vec<u32>,
    /// The `name_key` of each child in `data`.
    pub(crate) data_keys: Vec<u64>,
    pub(crate) keys: Vec<u32>,
    pub(crate) defaults: Vec<Str>,
    pub(crate) types: Vec<TypeData>,
    pub(crate) patterns: Vec<Pattern>,
    /// Keyword and argument of the statements that are not in a node's own fields.
    pub(crate) others: Vec<(Str, Str)>,
    pub(crate) files: Vec<String>,
    pub(crate) text: String,
    /// Name and namespace of the modules that have nodes here.
    pub(crate) modules: Vec<(Str, Str)>,
    pub(crate) diags: Vec<Diagnostic>,
}

/// How many children of one name key `Schema::named` counts before it searches: more than any
/// real model has.
const LONG_RUN: usize = 64;

/// How many of `keys`, which are sorted and not less than `key`, are `key`.
#[cold]
#[inline(never)]
fn rest_of_run(keys: &[u64], key: u64) -> usize {
    keys.partition_point(|&k| k == key)
}

impl Schema {
    /// The data children of `parent` called `name`.
    fn named(&self, parent: u32, name: &str) -> &[u32] {
        let Some(parent) = self.nodes.get(parent as usize) else { return &[] };
        let (ids, keys) = (span(&self.data, parent.data), span(&self.data_keys, parent.data));
        let key = name_key(name);
        let from = keys.partition_point(|&k| k < key);
        // Few children share their first eight bytes, so they are counted one by one. A long run
        // would make that slow, and is searched.
        let run = &keys[from..];
        let mut count = run[..run.len().min(LONG_RUN)].iter().take_while(|&&k| k == key).count();
        if count == LONG_RUN {
            count += rest_of_run(&run[LONG_RUN..], key);
        }
        let alike = &ids[from..from + count];
        // `alike` share their first eight bytes. For a name that short only the length can still
        // differ, so no text is compared.
        if name.len() <= 8 {
            return &alike[..alike.partition_point(|&id| self.nodes[id as usize].name.len as usize == name.len())];
        }
        let name_of = |id: u32| text_of(&self.text, self.nodes[id as usize].name);
        let from = if alike.len() > 1 { alike.partition_point(|&id| name_of(id) < name) } else { 0 };
        &alike[from..from + alike[from..].partition_point(|&id| name_of(id) == name)]
    }

    pub fn root(&self) -> Node<'_> {
        Node { schema: self, id: ROOT }
    }

    /// The node with this [`Node::id`].
    pub fn node(&self, id: u32) -> Option<Node<'_>> {
        ((id as usize) < self.nodes.len()).then_some(Node { schema: self, id })
    }

    /// The node at a path from the root, such as `/interface/subinterface/admin-state`: what
    /// [`Node::path`] gives. Choices and cases are not steps, key predicates
    /// (`/interface[name=mgmt0]/mtu`) are ignored, and a step may name its module
    /// (`/ietf-interfaces:interfaces`). An RPC, action or notification is a step, and so is its
    /// `input` or `output`: `/reset/input/delay`.
    pub fn find(&self, path: &str) -> Option<Node<'_>> {
        steps(path).try_fold(self.root(), |node, step| node.child(step).or_else(|| node.operation(step)))
    }

    /// Every node, the root first, each after its parent.
    pub fn nodes(&self) -> impl Iterator<Item = Node<'_>> {
        (0..self.nodes.len() as u32).map(move |id| Node { schema: self, id })
    }

    /// The number of nodes, including the root, choices and cases.
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.nodes.len() <= 1
    }

    /// What could not be compiled or breaks RFC 7950: unknown types, groupings and identities;
    /// augments and deviations without a target; restrictions that widen their type; duplicate
    /// names; leaves without a type; config lists without a key; leafrefs that lead to no leaf;
    /// defaults that do not fit their type. A fault in a grouping is reported once, at the
    /// grouping.
    pub fn diagnostics(&self) -> &[Diagnostic] {
        &self.diags
    }

    /// The patterns `regex` cannot run, which therefore accept any value. Compiles every pattern,
    /// which otherwise happens lazily on first use.
    pub fn unsupported_patterns(&self) -> Vec<&str> {
        let mut unsupported = Vec::new();
        for p in &self.patterns {
            let source = text_of(&self.text, p.src);
            if p.regex(source).is_none() {
                unsupported.push(source);
            }
        }
        unsupported
    }
}

/// A node of a [`Schema`].
#[derive(Clone, Copy)]
pub struct Node<'a> {
    schema: &'a Schema,
    id: u32,
}

impl std::fmt::Debug for Schema {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Schema of {} nodes", self.nodes.len())
    }
}

impl std::fmt::Debug for Node<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{:?} {}", self.kind(), self.path())
    }
}

impl<'a> Node<'a> {
    fn d(&self) -> &'a NodeData {
        &self.schema.nodes[self.id as usize]
    }

    fn has(&self, flag: u8) -> bool {
        self.d().flags & flag != 0
    }

    fn nodes(&self, index: &'a [u32], s: Span) -> impl Iterator<Item = Node<'a>> + 'a {
        let schema = self.schema;
        span(index, s).iter().map(move |&id| Node { schema, id })
    }

    /// The node's index in its schema: see [`Schema::node`].
    pub fn id(&self) -> u32 {
        self.id
    }

    /// The name, without prefix. Empty for the root.
    pub fn name(&self) -> &'a str {
        text_of(&self.schema.text, self.d().name)
    }

    pub fn kind(&self) -> NodeKind {
        self.d().kind
    }

    /// The module the node belongs to: where it is defined or, for a node from a grouping, where
    /// the grouping is used.
    pub fn module(&self) -> &'a str {
        text_of(&self.schema.text, self.schema.modules.get(self.d().module as usize).map_or(Str::NONE, |m| m.0))
    }

    /// The namespace of [`module`](Node::module).
    pub fn namespace(&self) -> &'a str {
        text_of(&self.schema.text, self.schema.modules.get(self.d().module as usize).map_or(Str::NONE, |m| m.1))
    }

    pub fn description(&self) -> &'a str {
        text_of(&self.schema.text, self.d().desc)
    }

    /// The units of a leaf, its own or its type's; empty if none are given.
    pub fn units(&self) -> &'a str {
        text_of(&self.schema.text, self.d().units)
    }

    /// The node this one is defined in, which may be a choice or a case. `None` for the root.
    pub fn parent(&self) -> Option<Node<'a>> {
        self.schema.node(self.d().parent)
    }

    /// The data child called `name`, found by binary search without allocating. Choices and cases
    /// are looked through.
    ///
    /// When two modules give a node children of one name (`/interfaces` of OpenConfig and of the
    /// IETF), `child("module-name:name")` picks one, as in RFC 7951. A bare name gives the first
    /// defined.
    #[inline]
    pub fn child(&self, name: &str) -> Option<Node<'a>> {
        let schema = self.schema;
        let (module, name) = split(name);
        schema.named(self.id, name).iter().map(|&id| Node { schema, id }).find(|n| module.is_none() || module == Some(n.module()))
    }

    /// The RPC, action, notification, input or output called `name` that is defined in the node.
    /// Few paths have one: it is kept out of the way of those that do not.
    #[cold]
    fn operation(&self, name: &str) -> Option<Node<'a>> {
        let (module, name) = split(name);
        let through = |kind: NodeKind| kind.is_data() || matches!(kind, NodeKind::Choice | NodeKind::Case);
        self.schema_children().find(|n| !through(n.kind()) && n.name() == name && module.map_or(true, |m| m == n.module()))
    }

    /// The data child called `name` that belongs to `module`.
    pub(crate) fn child_of(&self, module: &str, name: &str) -> Option<Node<'a>> {
        let schema = self.schema;
        schema.named(self.id, name).iter().map(|&id| Node { schema, id }).find(|n| n.module() == module)
    }

    /// The data children, sorted by name. Choices and cases are looked through.
    pub fn children(&self) -> impl Iterator<Item = Node<'a>> + 'a {
        self.nodes(&self.schema.data, self.d().data)
    }

    /// Everything defined in the node, in module order: choices, cases, actions and notifications
    /// too.
    pub fn schema_children(&self) -> impl Iterator<Item = Node<'a>> + 'a {
        self.nodes(&self.schema.kids, self.d().kids)
    }

    /// The key leaves of a list, in `key` order.
    pub fn keys(&self) -> impl Iterator<Item = Node<'a>> + 'a {
        self.nodes(&self.schema.keys, self.d().keys)
    }

    /// The type of a leaf or leaf-list.
    pub fn ty(&self) -> Option<Type<'a>> {
        let id = self.d().ty;
        (id != NONE).then_some(Type { schema: self.schema, id })
    }

    /// The default values: the node's own or, unless it is mandatory, its typedef's. A leaf has at
    /// most one.
    pub fn defaults(&self) -> impl Iterator<Item = &'a str> + 'a {
        let schema = self.schema;
        span(&schema.defaults, self.d().defaults).iter().map(move |&s| text_of(&schema.text, s))
    }

    pub fn default(&self) -> Option<&'a str> {
        self.defaults().next()
    }

    /// The leaf a leafref's path points to, if it is in this schema. A step of the path belongs to
    /// the module it names, or else to this leaf's module.
    pub fn leafref_target(&self) -> Option<Node<'a>> {
        self.schema.node(self.d().leafref)
    }

    /// Where the node is defined: its file and the byte offset of its statement (see
    /// [`line_col`](crate::line_col)). A node from a grouping points into the grouping.
    pub fn source(&self) -> Option<(&'a str, usize)> {
        let (file, at) = self.d().source;
        Some((self.schema.files.get(file as usize)?, at as usize))
    }

    /// The node's other statements as (keyword, argument): `when`, `must`, `if-feature`,
    /// `presence`, `min-elements`, `max-elements`, `unique`, and extensions, whose keyword is
    /// `module-name:extension`. The `when` and `if-feature` of the `uses` or `augment` that brought
    /// the node are included. An `if-feature` argument has module names for prefixes.
    pub fn statements(&self) -> impl Iterator<Item = (&'a str, &'a str)> + 'a {
        let schema = self.schema;
        span(&schema.others, self.d().others).iter().map(move |&(keyword, arg)| (text_of(&schema.text, keyword), text_of(&schema.text, arg)))
    }

    /// The arguments of the node's `keyword` statements: see [`statements`](Node::statements).
    pub fn statement<'k>(&self, keyword: &'k str) -> impl Iterator<Item = &'a str> + 'k
    where
        'a: 'k,
    {
        self.statements().filter(move |s| s.0 == keyword).map(|s| s.1)
    }

    /// Whether the node's own `if-feature` statements hold, with `enabled(module, feature)` saying
    /// which features are on. Parents are not checked:
    /// [`compile_with_features`](crate::Modules::compile_with_features) builds a schema without
    /// what a device lacks.
    pub fn enabled(&self, enabled: impl Fn(&str, &str) -> bool) -> bool {
        self.statement("if-feature").all(|expr| crate::feature::holds(expr, &enabled))
    }

    /// `min-elements` of a list or leaf-list; 0 if unset.
    pub fn min_elements(&self) -> u64 {
        self.statement("min-elements").next().and_then(|n| n.parse().ok()).unwrap_or(0)
    }

    /// `max-elements` of a list or leaf-list, if limited.
    pub fn max_elements(&self) -> Option<u64> {
        self.statement("max-elements").next()?.parse().ok()
    }

    /// Whether the node is configuration (`config true`, own or inherited) rather than state.
    pub fn is_config(&self) -> bool {
        self.has(flag::CONFIG)
    }

    pub fn is_mandatory(&self) -> bool {
        self.has(flag::MANDATORY)
    }

    /// Whether a container has `presence`.
    pub fn is_presence(&self) -> bool {
        self.has(flag::PRESENCE)
    }

    /// Whether a leaf is a key of its list.
    pub fn is_key(&self) -> bool {
        self.has(flag::KEY)
    }

    /// `ordered-by user`.
    pub fn is_user_ordered(&self) -> bool {
        self.has(flag::USER_ORDERED)
    }

    pub fn is_deprecated(&self) -> bool {
        self.has(flag::DEPRECATED)
    }

    pub fn is_obsolete(&self) -> bool {
        self.has(flag::OBSOLETE)
    }

    /// Checks a value for this leaf as it is written in a config, without quotes. A leafref is
    /// checked against the type of the leaf it points to. See [`Type::validate`].
    pub fn validate(&self, value: &str) -> Result<(), ValueError> {
        let mut leaf = *self;
        // Leafrefs may chain; the bound stops a cycle.
        for _ in 0..8 {
            match leaf.leafref_target() {
                Some(target) => leaf = target,
                None => break,
            }
        }
        match leaf.ty() {
            Some(ty) => ty.validate(value),
            None => Ok(()),
        }
    }

    /// The path from the root, as in `/interface/subinterface/admin-state`, which
    /// [`Schema::find`] takes. Choices and cases are left out; the RPC, action or notification a
    /// node is in is a step, as is its `input` or `output`.
    pub fn path(&self) -> String {
        let mut names = Vec::new();
        let mut node = *self;
        while let Some(parent) = node.parent() {
            if !matches!(node.kind(), NodeKind::Choice | NodeKind::Case) {
                names.push(node.name());
            }
            node = parent;
        }
        let mut path = String::new();
        for name in names.iter().rev() {
            path.push('/');
            path.push_str(name);
        }
        path
    }
}
