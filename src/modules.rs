//! Parsed modules, and name resolution between them.

use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;

use crate::parse::{File, Kw, PIECE};
use crate::{Diagnostic, Map, NONE};

/// A file's header, and its typedef and grouping tables.
#[derive(Default)]
pub(crate) struct Info {
    pub name: String,
    pub namespace: String,
    /// The module's own prefix; for a submodule, its `belongs-to` prefix.
    pub prefix: String,
    pub revision: String,
    pub submodule: bool,
    belongs_to: String,
    /// (prefix, module, revision-date) of each import; the date is empty if absent.
    imports: Vec<(String, String, String)>,
    /// Import prefix to the file of the imported module; `NONE` if it is not loaded.
    prefixes: Map<String, u32>,
    /// (name, revision-date) of each include.
    includes: Vec<(String, String)>,
    /// By name: (enclosing statement, own statement).
    typedefs: Map<String, Vec<(u32, u32)>>,
    groupings: Map<String, Vec<(u32, u32)>>,
    /// The file of the owning module: itself, unless a submodule.
    pub main: u32,
    /// For a module: its file, then those of its submodules.
    pub group: Vec<u32>,
}

/// Parsed YANG modules, ready to compile into a [`Schema`](crate::Schema). Holding one costs about
/// the size of the files; a schema does not refer to it.
pub struct Modules {
    pub(crate) files: Vec<File>,
    pub(crate) info: Vec<Info>,
    /// Module or submodule name to its file: the latest revision.
    pub(crate) by_name: Map<String, u32>,
    diags: Vec<Diagnostic>,
}

/// Splits `prefix:name`.
pub(crate) fn split(name: &str) -> (Option<&str>, &str) {
    match name.split_once(':') {
        Some((prefix, local)) => (Some(prefix), local),
        None => (None, name),
    }
}

fn index(f: &File) -> Option<Info> {
    let submodule = match f.stmts.first()?.kw {
        Kw::Module => false,
        Kw::Submodule => true,
        _ => return None,
    };
    let mut info = Info { name: f.arg(0).into_owned(), submodule, ..Info::default() };
    let revision_date = |c: u32| f.find(c, Kw::RevisionDate).map_or(String::new(), |date| f.arg(date).into_owned());
    for c in f.children(0) {
        match f.stmts[c as usize].kw {
            Kw::Prefix => info.prefix = f.arg(c).into_owned(),
            Kw::Namespace => info.namespace = f.arg(c).into_owned(),
            Kw::BelongsTo => {
                info.belongs_to = f.arg(c).into_owned();
                if let Some(p) = f.find(c, Kw::Prefix) {
                    info.prefix = f.arg(p).into_owned();
                }
            }
            Kw::Import => {
                if let Some(p) = f.find(c, Kw::Prefix) {
                    info.imports.push((f.arg(p).into_owned(), f.arg(c).into_owned(), revision_date(c)));
                }
            }
            Kw::Include => info.includes.push((f.arg(c).into_owned(), revision_date(c))),
            Kw::Revision => {
                let date = f.arg(c);
                if &*date > info.revision.as_str() {
                    info.revision = date.into_owned();
                }
            }
            _ => {}
        }
    }
    for (i, st) in f.stmts.iter().enumerate() {
        let table = match st.kw {
            Kw::Typedef => &mut info.typedefs,
            Kw::Grouping => &mut info.groupings,
            _ => continue,
        };
        table.entry(f.arg(i as u32).into_owned()).or_default().push((st.parent, i as u32));
    }
    Some(info)
}

/// Collects the `.yang` files under `dir` with their sizes.
fn walk(dir: &Path, skip_dirs: &[&str], depth: u32, out: &mut Vec<(u64, PathBuf)>) -> io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let Ok(entry) = entry else { continue };
        let path = entry.path();
        let name = entry.file_name();
        let name = name.to_string_lossy();
        let Ok(meta) = fs::metadata(&path) else { continue };
        if meta.is_dir() {
            if depth < 32 && !skip_dirs.contains(&&*name) {
                let _ = walk(&path, skip_dirs, depth + 1, out);
            }
        } else if name.ends_with(".yang") {
            out.push((meta.len(), path));
        }
    }
    Ok(())
}

/// Reads a file of `size` bytes, a large one on up to `threads` threads: most of the time goes to
/// page faults on the new buffer.
fn read_bytes(path: &Path, size: usize, threads: usize) -> io::Result<Vec<u8>> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::FileExt;
        let count = (size / PIECE).min(threads);
        if count > 1 {
            let file = fs::File::open(path)?;
            let mut bytes = vec![0; size];
            let piece = size / count + 1;
            let read = thread::scope(|scope| {
                let file = &file;
                let readers: Vec<_> = bytes.chunks_mut(piece).enumerate().map(|(k, part)| scope.spawn(move || file.read_exact_at(part, (k * piece) as u64))).collect();
                readers.into_iter().all(|r| matches!(r.join(), Ok(Ok(()))))
            });
            // The file changed size meanwhile: fall back to a plain read.
            if read && file.metadata()?.len() == size as u64 {
                return Ok(bytes);
            }
        }
    }
    let _ = (size, threads);
    fs::read(path)
}

fn read(path: &Path, size: usize, threads: usize) -> (Option<Info>, File) {
    let name = path.to_string_lossy().into_owned();
    let file = match read_bytes(path, size, threads) {
        Ok(bytes) => {
            let src = String::from_utf8(bytes).unwrap_or_else(|e| String::from_utf8_lossy(e.as_bytes()).into_owned());
            File::parse_on(name, src, threads)
        }
        Err(_) => File { path: name, src: String::new(), stmts: Vec::new(), errors: vec![(0, "cannot read the file")] },
    };
    (index(&file), file)
}

impl std::fmt::Debug for Modules {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Modules of {} files", self.files.len())
    }
}

impl Modules {
    /// Parses every `.yang` file under `dir` on all cores, skipping directories named in
    /// `skip_dirs`. Fails only if `dir` cannot be read: an unreadable or malformed file becomes a
    /// diagnostic.
    pub fn load_dir(dir: impl AsRef<Path>, skip_dirs: &[&str]) -> io::Result<Modules> {
        let mut paths = Vec::new();
        walk(dir.as_ref(), skip_dirs, 0, &mut paths)?;
        paths.sort_by(|a, b| a.1.cmp(&b.1));

        // Largest first, so that a huge file does not start last and set the wall time.
        let mut order: Vec<usize> = (0..paths.len()).collect();
        order.sort_by_key(|&i| std::cmp::Reverse(paths[i].0));
        let next = AtomicUsize::new(0);
        let cores = thread::available_parallelism().map_or(1, |n| n.get());
        let threads = cores.min(paths.len()).max(1);
        let done: Vec<Vec<_>> = thread::scope(|scope| {
            let mut workers = Vec::new();
            for _ in 0..threads {
                workers.push(scope.spawn(|| {
                    let mut out = Vec::new();
                    // ponytail: a large file spawns its own threads on top of these,
                    // oversubscribing the cores when a directory has many. One queue for files and
                    // pieces if that shows up.
                    while let Some(&i) = order.get(next.fetch_add(1, Ordering::Relaxed)) {
                        out.push((i, read(&paths[i].1, paths[i].0 as usize, cores)));
                    }
                    out
                }));
            }
            workers.into_iter().map(|w| w.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic))).collect()
        });

        let mut files: Vec<Option<(Option<Info>, File)>> = paths.iter().map(|_| None).collect();
        for (i, f) in done.into_iter().flatten() {
            files[i] = Some(f);
        }
        Ok(Modules::link(files.into_iter().flatten().collect()))
    }

    /// Parses modules held in memory, as (file name, text).
    pub fn from_sources(sources: &[(&str, &str)]) -> Modules {
        let parsed = sources.iter().map(|&(name, text)| File::parse(name, text.to_string()));
        Modules::link(parsed.map(|f| (index(&f), f)).collect())
    }

    /// Builds the set: diagnostics, latest revisions, import prefixes and submodule groups.
    fn link(parsed: Vec<(Option<Info>, File)>) -> Modules {
        let mut ms = Modules { files: Vec::new(), info: Vec::new(), by_name: Map::default(), diags: Vec::new() };
        for (info, f) in parsed {
            for &(at, what) in &f.errors {
                let (line, col) = f.line_col(at);
                ms.diags.push(Diagnostic { file: f.path.clone(), line, col, message: what.to_string() });
            }
            match info {
                Some(info) => {
                    ms.files.push(f);
                    ms.info.push(info);
                }
                None if f.errors.is_empty() => {
                    ms.diags.push(Diagnostic { file: f.path, line: 1, col: 1, message: "not a YANG module".to_string() });
                }
                None => {}
            }
        }

        let mut loaded: Map<(&str, &str), usize> = Map::default();
        for (i, info) in ms.info.iter().enumerate() {
            let lacks = [(info.prefix.is_empty(), "prefix"), (info.namespace.is_empty() && !info.submodule, "namespace")];
            for (_, what) in lacks.into_iter().filter(|lack| lack.0) {
                ms.diags.push(Diagnostic { file: ms.files[i].path.clone(), line: 1, col: 1, message: format!("{} has no {what}", info.name) });
            }
            // The first file of a module and revision is the one used.
            if let Some(&first) = loaded.get(&(info.name.as_str(), info.revision.as_str())) {
                let message = format!("{} is already loaded from {}: this file is not used", info.name, ms.files[first].path);
                ms.diags.push(Diagnostic { file: ms.files[i].path.clone(), line: 1, col: 1, message });
                continue;
            }
            loaded.insert((info.name.as_str(), info.revision.as_str()), i);
            let newer = match ms.by_name.get(&info.name) {
                Some(&old) => info.revision > ms.info[old as usize].revision,
                None => true,
            };
            if newer {
                ms.by_name.insert(info.name.clone(), i as u32);
            }
        }

        for f in &ms.files {
            for c in f.children(0) {
                let what = match f.stmts[c as usize].kw {
                    Kw::Import | Kw::BelongsTo => "module",
                    Kw::Include => "submodule",
                    _ => continue,
                };
                let name = f.arg(c);
                let date = f.find(c, Kw::RevisionDate).map(|date| f.arg(date));
                let message = match ms.by_name.get(&*name) {
                    None => format!("no such {what}: {name}"),
                    Some(_) => match date.filter(|date| ms.revision(&name, date).is_none()) {
                        Some(date) => format!("no revision {date} of {what} {name}: the latest is taken"),
                        None => continue,
                    },
                };
                let (line, col) = f.line_col(f.offset(c));
                ms.diags.push(Diagnostic { file: f.path.clone(), line, col, message });
            }
        }

        for i in 0..ms.info.len() {
            let mut main = i as u32;
            if ms.info[i].submodule {
                if let Some(&m) = ms.by_name.get(&ms.info[i].belongs_to) {
                    if !ms.info[m as usize].submodule {
                        main = m;
                    }
                }
            }
            ms.info[i].main = main;
        }
        for i in 0..ms.info.len() {
            let mut prefixes = Map::default();
            // The first import of a prefix wins.
            for (prefix, module, date) in &ms.info[i].imports {
                let main = ms.file_of(module, date).map_or(NONE, |f| ms.info[f as usize].main);
                prefixes.entry(prefix.clone()).or_insert(main);
            }
            ms.info[i].prefixes = prefixes;
        }
        for i in 0..ms.info.len() {
            if ms.info[i].submodule {
                continue;
            }
            // Submodules may include each other: follow includes transitively.
            let mut group = vec![i as u32];
            let mut k = 0;
            while k < group.len() {
                let from = group[k] as usize;
                for (name, date) in &ms.info[from].includes {
                    if let Some(f) = ms.file_of(name, date) {
                        if ms.info[f as usize].submodule && !group.contains(&f) {
                            group.push(f);
                        }
                    }
                }
                k += 1;
            }
            ms.info[i].group = group;
        }
        ms
    }

    /// The file of revision `date` of a module or submodule.
    fn revision(&self, name: &str, date: &str) -> Option<u32> {
        let latest = *self.by_name.get(name)?;
        if self.info[latest as usize].revision == date {
            return Some(latest);
        }
        // ponytail: a linear scan, reached only by an import of a revision that is not the latest.
        // Index by (name, revision) if those become common.
        self.info.iter().position(|info| info.name == name && info.revision == date).map(|f| f as u32)
    }

    /// The file an `import` or `include` of `name` resolves to: that of its `revision-date` (RFC
    /// 7950, 7.1.5.1) if given and loaded, else the latest.
    fn file_of(&self, name: &str, date: &str) -> Option<u32> {
        let dated = if date.is_empty() { None } else { self.revision(name, date) };
        dated.or_else(|| self.by_name.get(name).copied())
    }

    /// The parsed files, for access to the raw statements.
    pub fn files(&self) -> &[File] {
        &self.files
    }

    /// Syntax errors, files that are not modules, modules without a namespace or prefix, a module
    /// loaded twice, and imports or includes of what is not loaded.
    pub fn diagnostics(&self) -> &[Diagnostic] {
        &self.diags
    }

    /// The file of the module `prefix` names in `file`; the file's own module without a prefix. An
    /// import with a `revision-date` gives that revision's file, for its typedefs and groupings:
    /// nodes, identities and features always come from the latest.
    pub(crate) fn module_of(&self, file: u32, prefix: Option<&str>) -> Option<u32> {
        let info = &self.info[file as usize];
        let Some(prefix) = prefix.filter(|&p| p != info.prefix) else { return Some(info.main) };
        info.prefixes.get(prefix).copied().filter(|&main| main != NONE)
    }

    /// Resolves the typedef or grouping `name` used at statement `at` of `file` to (file,
    /// statement). An unprefixed name is looked up in the enclosing statements first.
    pub(crate) fn definition(&self, grouping: bool, file: u32, at: u32, name: &str) -> Option<(u32, u32)> {
        let (prefix, local) = split(name);
        let own = &self.info[file as usize];
        if prefix.is_some_and(|p| p != own.prefix) {
            return self.top_definition(grouping, self.module_of(file, prefix)?, local);
        }
        let table = if grouping { &own.groupings } else { &own.typedefs };
        if let Some(found) = table.get(local) {
            let stmts = &self.files[file as usize].stmts;
            let mut scope = at;
            while let Some(st) = stmts.get(scope as usize) {
                scope = st.parent;
                if let Some(d) = found.iter().find(|d| d.0 == scope) {
                    return Some((file, d.1));
                }
            }
        }
        self.top_definition(grouping, own.main, local)
    }

    /// A top-level typedef or grouping of a module or its submodules.
    fn top_definition(&self, grouping: bool, main: u32, local: &str) -> Option<(u32, u32)> {
        for &f in &self.info[main as usize].group {
            let info = &self.info[f as usize];
            let table = if grouping { &info.groupings } else { &info.typedefs };
            if let Some(d) = table.get(local).and_then(|found| found.iter().find(|d| d.0 == 0)) {
                return Some((f, d.1));
            }
        }
        None
    }
}
