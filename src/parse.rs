//! Zero-copy YANG statement parser (RFC 7950, section 6).
//!
//! A module is read as a tree of `keyword [argument] (";" | "{" statements "}")` with no grammar,
//! so a construct the compiler does not understand costs only itself. Statements are stored in one
//! vector in source order: those nested in a statement follow it, up to its [`Stmt::end`].

use std::borrow::Cow;
use std::thread;

use memchr::{memchr, memchr2, memmem};

use crate::NONE;

macro_rules! keywords {
    ($($name:ident = $text:literal,)*) => {
        /// A statement keyword. `Ext` is an extension statement (`prefix:name`), `Unknown` anything
        /// else that is not YANG.
        #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
        #[repr(u8)]
        pub enum Kw { $($name,)* Ext, Unknown }

        impl Kw {
            /// The number of variants.
            pub const COUNT: usize = Kw::Unknown as usize + 1;

            fn of(word: &[u8]) -> Kw {
                match word {
                    $($text => Kw::$name,)*
                    _ if word.contains(&b':') => Kw::Ext,
                    _ => Kw::Unknown,
                }
            }
        }
    };
}

keywords! {
    Action = b"action",
    Anydata = b"anydata",
    Anyxml = b"anyxml",
    Argument = b"argument",
    Augment = b"augment",
    Base = b"base",
    BelongsTo = b"belongs-to",
    Bit = b"bit",
    Case = b"case",
    Choice = b"choice",
    Config = b"config",
    Contact = b"contact",
    Container = b"container",
    Default = b"default",
    Description = b"description",
    Deviate = b"deviate",
    Deviation = b"deviation",
    Enum = b"enum",
    ErrorAppTag = b"error-app-tag",
    ErrorMessage = b"error-message",
    Extension = b"extension",
    Feature = b"feature",
    FractionDigits = b"fraction-digits",
    Grouping = b"grouping",
    Identity = b"identity",
    IfFeature = b"if-feature",
    Import = b"import",
    Include = b"include",
    Input = b"input",
    Key = b"key",
    Leaf = b"leaf",
    LeafList = b"leaf-list",
    Length = b"length",
    List = b"list",
    Mandatory = b"mandatory",
    MaxElements = b"max-elements",
    MinElements = b"min-elements",
    Modifier = b"modifier",
    Module = b"module",
    Must = b"must",
    Namespace = b"namespace",
    Notification = b"notification",
    OrderedBy = b"ordered-by",
    Organization = b"organization",
    Output = b"output",
    Path = b"path",
    Pattern = b"pattern",
    Position = b"position",
    Prefix = b"prefix",
    Presence = b"presence",
    Range = b"range",
    Reference = b"reference",
    Refine = b"refine",
    RequireInstance = b"require-instance",
    Revision = b"revision",
    RevisionDate = b"revision-date",
    Rpc = b"rpc",
    Status = b"status",
    Submodule = b"submodule",
    Type = b"type",
    Typedef = b"typedef",
    Unique = b"unique",
    Units = b"units",
    Uses = b"uses",
    Value = b"value",
    When = b"when",
    YangVersion = b"yang-version",
    YinElement = b"yin-element",
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Arg {
    None,
    /// The argument is the source text as it stands.
    Raw,
    /// Quoted strings that need work: escapes, indentation to trim, pieces joined with `+`.
    Cook,
}

/// One statement. Its text is read through the [`File`] it is in.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Stmt {
    pub kw: Kw,
    arg: Arg,
    kw_at: u32,
    arg_at: u32,
    arg_end: u32,
    /// Index one past the last statement nested in this one.
    pub end: u32,
    /// Index of the enclosing statement, `u32::MAX` at the top level.
    pub parent: u32,
}

/// A parsed source file.
pub struct File {
    pub path: String,
    pub src: String,
    /// Every statement, in source order.
    pub stmts: Vec<Stmt>,
    /// Syntax errors: byte offset and what was wrong. Parsing went on after each.
    pub errors: Vec<(u32, &'static str)>,
}

/// Indices of the statements directly inside one statement.
pub struct Children<'a> {
    stmts: &'a [Stmt],
    at: u32,
    end: u32,
}

impl Iterator for Children<'_> {
    type Item = u32;

    fn next(&mut self) -> Option<u32> {
        if self.at >= self.end {
            return None;
        }
        let i = self.at;
        self.at = self.stmts.get(i as usize).map_or(self.end, |s| s.end.max(i + 1));
        Some(i)
    }
}

const MAX_ERRORS: usize = 100;

/// Minimum bytes per thread when a file is parsed in pieces.
pub(crate) const PIECE: usize = 1 << 20;

fn is_space(c: u8) -> bool {
    matches!(c, b' ' | b'\n' | b'\t' | b'\r')
}

/// Bytes that end a keyword or an unquoted argument. `/` only does so where a comment starts.
const STOPS: [bool; 256] = {
    let mut stops = [false; 256];
    let bytes = b" \n\t\r;{}\"'/";
    let mut i = 0;
    while i < bytes.len() {
        stops[bytes[i] as usize] = true;
        i += 1;
    }
    stops
};

/// Where the keyword or unquoted argument that starts at `i` ends.
fn word_end(s: &[u8], mut i: usize) -> usize {
    while let Some(&c) = s.get(i) {
        if STOPS[c as usize] && (c != b'/' || matches!(s.get(i + 1), Some(b'/') | Some(b'*'))) {
            break;
        }
        i += 1;
    }
    i
}

/// Skips whitespace and comments.
fn skip(s: &[u8], mut i: usize) -> usize {
    let n = s.len();
    loop {
        // Most whitespace is indentation: skip spaces eight at a time, other whitespace byte by
        // byte.
        loop {
            while let Some(Ok(eight)) = s.get(i..i + 8).map(<[u8; 8]>::try_from) {
                let others = u64::from_le_bytes(eight) ^ u64::from_le_bytes([b' '; 8]);
                i += (others.trailing_zeros() / 8) as usize;
                if others != 0 {
                    break;
                }
            }
            if i < n && is_space(s[i]) {
                i += 1;
            } else {
                break;
            }
        }
        if i + 1 < n && s[i] == b'/' {
            if s[i + 1] == b'/' {
                i = memchr(b'\n', &s[i..]).map_or(n, |at| i + at);
                continue;
            }
            if s[i + 1] == b'*' {
                i = memmem::find(&s[i + 2..], b"*/").map_or(n, |at| i + 2 + at + 2);
                continue;
            }
        }
        return i;
    }
}

/// Scans the quoted string at `i`. Returns the start and end of its content (the end is `s.len()`
/// if it is never closed), the offset after it, and whether the content is the value as it stands.
fn quoted(s: &[u8], i: usize) -> (usize, usize, usize, bool) {
    let n = s.len();
    let from = i + 1;
    let mut j = from;
    let mut plain = true;
    if s[i] == b'\'' {
        j = memchr(b'\'', &s[j..]).map_or(n, |at| j + at);
    } else {
        loop {
            j = memchr2(b'"', b'\\', &s[j..]).map_or(n, |at| j + at);
            if j >= n || s[j] == b'"' {
                break;
            }
            plain = false;
            j = (j + 2).min(n); // whatever is escaped, a quote too
        }
        // A string that spans lines has indentation to strip.
        plain = plain && memchr(b'\n', &s[from.min(j)..j]).is_none();
    }
    (from, j, (j + 1).min(n), plain)
}

/// Appends the value of an argument made of quoted strings: `src[from..to]`, quotes and `+`
/// included.
fn cook(src: &str, from: usize, to: usize, out: &mut String) {
    let s = src.as_bytes();
    let mut i = from;
    loop {
        i = skip(s, i);
        if i >= to {
            return;
        }
        match s[i] {
            b'\'' => {
                let (a, b, after, _) = quoted(s, i);
                out.push_str(src.get(a..b).unwrap_or(""));
                i = after;
            }
            b'"' => {
                let (a, b, after, _) = quoted(s, i);
                unquote(src, i, a, b, out);
                i = after;
            }
            _ => i += 1, // the `+` between two strings
        }
    }
}

/// Appends the value of a double-quoted string (RFC 7950, 6.1.3) with content `src[a..b]` and
/// opening quote at `q`: escapes are replaced, trailing whitespace is dropped from each line, and
/// continuation lines lose their indentation up to the quote's column.
fn unquote(src: &str, q: usize, a: usize, b: usize, out: &mut String) {
    let s = src.as_bytes();
    let mut indent = 1;
    let mut k = q;
    while k > 0 && s[k - 1] != b'\n' {
        k -= 1;
        indent += if s[k] == b'\t' { 8 } else { 1 };
    }

    let mut i = a;
    let mut run = a; // start of the text not copied yet
    let mut line = out.len(); // where the current line starts in `out`: trimming stops there
    while i < b {
        // Text between backslashes and line breaks is copied whole.
        i = memchr2(b'\\', b'\n', &s[i..b]).map_or(b, |at| i + at);
        if i >= b {
            break;
        }
        match s[i] {
            b'\\' if i + 1 < b => {
                out.push_str(src.get(run..i).unwrap_or(""));
                let escaped = match s[i + 1] {
                    b'n' => Some('\n'),
                    b't' => Some('\t'),
                    b'"' => Some('"'),
                    b'\\' => Some('\\'),
                    _ => None, // YANG 1 keeps any other backslash as it is
                };
                match escaped {
                    Some(c) => {
                        out.push(c);
                        i += 2;
                    }
                    None => {
                        out.push('\\');
                        i += 1;
                    }
                }
                run = i;
                line = out.len(); // an escaped tab is no trailing whitespace
            }
            b'\n' => {
                out.push_str(src.get(run..i).unwrap_or(""));
                let kept = out[line..].trim_end_matches([' ', '\t', '\r']).len();
                out.truncate(line + kept);
                out.push('\n');
                line = out.len();
                i += 1;
                let mut col = 0;
                while i < b && col < indent {
                    match s[i] {
                        b' ' => col += 1,
                        b'\t' => {
                            col += 8;
                            // the part of a tab that reaches past the indentation stays, as spaces
                            for _ in indent..col {
                                out.push(' ');
                            }
                        }
                        _ => break,
                    }
                    i += 1;
                }
                run = i;
            }
            _ => i += 1,
        }
    }
    out.push_str(src.get(run..b).unwrap_or(""));
}

/// The statements of one part of a file.
struct Scan {
    stmts: Vec<Stmt>,
    errors: Vec<(u32, &'static str)>,
    /// Statements whose block is still open at the end of the part.
    open: Vec<u32>,
    /// For each `}` closing a block opened before the part: the statement count at that point.
    closes: Vec<u32>,
    /// Offset of the first statement after the part.
    end: usize,
}

/// Scans the statements that start in `s[from..to]`; `end` and `parent` count from the first of
/// them. A `}` with no block to close is an error in a `whole` file, and closes a block of an
/// earlier part otherwise.
fn scan(s: &[u8], from: usize, to: usize, whole: bool) -> Scan {
    let mut stmts: Vec<Stmt> = Vec::with_capacity((to - from) / 40 + 8);
    let mut errors: Vec<(u32, &'static str)> = Vec::new();
    let mut error = |at: usize, what: &'static str| {
        if errors.len() < MAX_ERRORS {
            errors.push((at as u32, what));
        }
    };
    let n = s.len();
    let mut open: Vec<u32> = Vec::new();
    let mut closes = Vec::new();
    let mut i = from;
    loop {
        i = skip(s, i);
        if i >= to {
            break;
        }
        match s[i] {
            b'}' => {
                match open.pop() {
                    Some(o) => stmts[o as usize].end = stmts.len() as u32,
                    None if whole => error(i, "unexpected '}'"),
                    None => closes.push(stmts.len() as u32),
                }
                i += 1;
                continue;
            }
            b';' => {
                i += 1;
                continue;
            }
            b'{' => {
                // A block without a statement gets one, so that its `}` closes it.
                error(i, "unexpected '{'");
                let idx = stmts.len() as u32;
                stmts.push(Stmt {
                    kw: Kw::Unknown,
                    arg: Arg::None,
                    kw_at: i as u32,
                    arg_at: i as u32,
                    arg_end: i as u32,
                    end: idx + 1,
                    parent: open.last().copied().unwrap_or(NONE),
                });
                open.push(idx);
                i += 1;
                continue;
            }
            b'"' | b'\'' => {
                error(i, "expected a keyword");
                i = quoted(s, i).2;
                continue;
            }
            _ => {}
        }

        let kw_at = i;
        i = word_end(s, i);
        let kw = Kw::of(&s[kw_at..i]);

        i = skip(s, i);
        let (mut arg, mut arg_at, mut arg_end) = (Arg::None, i, i);
        if i < n && !matches!(s[i], b';' | b'{' | b'}') {
            if s[i] == b'"' || s[i] == b'\'' {
                let (from, to, mut end, plain) = quoted(s, i);
                let mut closed = to < n;
                let mut cooked = !plain;
                // "a" + "b" + ...
                loop {
                    let plus = skip(s, end);
                    if plus >= n || s[plus] != b'+' {
                        break;
                    }
                    let next = skip(s, plus + 1);
                    if next >= n || (s[next] != b'"' && s[next] != b'\'') {
                        break;
                    }
                    let (_, to, after, _) = quoted(s, next);
                    closed = to < n;
                    end = after;
                    cooked = true;
                }
                if !closed {
                    error(i, "string is never closed");
                }
                if cooked {
                    (arg, arg_at, arg_end) = (Arg::Cook, i, end);
                } else {
                    (arg, arg_at, arg_end) = (Arg::Raw, from, to);
                }
                i = end;
            } else {
                i = word_end(s, i);
                (arg, arg_end) = (Arg::Raw, i);
            }
            i = skip(s, i);
        }

        let idx = stmts.len() as u32;
        stmts.push(Stmt {
            kw,
            arg,
            kw_at: kw_at as u32,
            arg_at: arg_at as u32,
            arg_end: arg_end as u32,
            end: idx + 1,
            parent: open.last().copied().unwrap_or(NONE),
        });
        if i < n && s[i] == b';' {
            i += 1;
        } else if i < n && s[i] == b'{' {
            open.push(idx);
            i += 1;
        } else {
            error(i, "expected ';' or '{'");
        }
    }
    Scan { stmts, errors, open, closes, end: i }
}

/// A place to split a file: the statement after the first line at or past `from` that is only `}`.
/// Strings and comments seldom contain such a line, and `pieces` detects when one does.
fn cut(s: &[u8], from: usize) -> Option<usize> {
    let mut line = from + memchr(b'\n', s.get(from..)?)? + 1;
    loop {
        let end = line + memchr(b'\n', &s[line..])?;
        if s[line..end].iter().filter(|&&c| !is_space(c)).eq(b"}") {
            return Some(skip(s, end));
        }
        line = end + 1;
    }
}

/// Parses a file as `count` pieces, one thread each. `None` if the result could differ from a
/// sequential parse: the file has a syntax error, or a piece starts inside a string or comment.
fn pieces(s: &[u8], count: usize) -> Option<Vec<Stmt>> {
    let mut starts = vec![skip(s, if s.starts_with(&[0xEF, 0xBB, 0xBF]) { 3 } else { 0 })];
    for k in 1..count {
        let at = cut(s, s.len() / count * k)?;
        if at > starts[starts.len() - 1] {
            starts.push(at);
        }
    }
    starts.push(s.len());
    let scans = thread::scope(|scope| {
        let others: Vec<_> = starts.windows(2).skip(1).map(|w| (w[0], w[1])).map(|(from, to)| scope.spawn(move || scan(s, from, to, false))).collect();
        let mut scans = vec![scan(s, starts[0], starts[1], false)];
        for other in others {
            scans.push(other.join().ok()?);
        }
        Some(scans)
    })?;

    let mut stmts: Vec<Stmt> = Vec::with_capacity(scans.iter().map(|p| p.stmts.len()).sum());
    let mut open: Vec<u32> = Vec::new();
    for (piece, next) in scans.iter().zip(&starts[1..]) {
        // A piece that starts inside a string or comment shows as the piece before it ending
        // elsewhere.
        if piece.end != *next || !piece.errors.is_empty() {
            return None;
        }
        let base = stmts.len() as u32;
        let mut closes = piece.closes.iter().peekable();
        for (k, st) in piece.stmts.iter().enumerate() {
            while closes.next_if_eq(&&(k as u32)).is_some() {
                stmts[open.pop()? as usize].end = base + k as u32;
            }
            let parent = if st.parent == NONE { open.last().copied().unwrap_or(NONE) } else { st.parent + base };
            stmts.push(Stmt { end: st.end + base, parent, ..*st });
        }
        for _ in closes {
            stmts[open.pop()? as usize].end = stmts.len() as u32;
        }
        open.extend(piece.open.iter().map(|o| o + base));
    }
    open.is_empty().then_some(stmts)
}

impl File {
    /// Parses one module. Never fails: syntax errors are recorded in `errors` and parsing
    /// continues.
    pub fn parse(path: impl Into<String>, src: String) -> File {
        File::parse_on(path, src, 1)
    }

    /// [`parse`](File::parse) on up to `threads` threads, for a file of megabytes. The result is
    /// the same.
    pub(crate) fn parse_on(path: impl Into<String>, src: String, threads: usize) -> File {
        let s = src.as_bytes();
        let n = s.len();
        if n >= NONE as usize {
            return File { path: path.into(), src, stmts: Vec::new(), errors: vec![(0, "file too large")] };
        }
        let count = (n / PIECE).min(threads);
        if let Some(stmts) = (count > 1).then(|| pieces(s, count)).flatten() {
            return File { path: path.into(), src, stmts, errors: Vec::new() };
        }
        let Scan { mut stmts, mut errors, open, .. } = scan(s, if s.starts_with(&[0xEF, 0xBB, 0xBF]) { 3 } else { 0 }, n, true);
        if !open.is_empty() {
            if errors.len() < MAX_ERRORS {
                errors.push((n as u32, "unexpected end of file: a '{' is never closed"));
            }
            let end = stmts.len() as u32;
            for o in open {
                stmts[o as usize].end = end;
            }
        }
        File { path: path.into(), src, stmts, errors }
    }

    /// The top-level statements: normally one, the `module` or `submodule`.
    pub fn top(&self) -> Children<'_> {
        Children { stmts: &self.stmts, at: 0, end: self.stmts.len() as u32 }
    }

    /// The statements directly inside statement `i`.
    pub fn children(&self, i: u32) -> Children<'_> {
        let end = self.stmts.get(i as usize).map_or(0, |s| s.end);
        Children { stmts: &self.stmts, at: i.saturating_add(1), end }
    }

    /// Sibling statements from `from` up to `to`, which is the end of one of them.
    pub(crate) fn range(&self, from: u32, to: u32) -> Children<'_> {
        Children { stmts: &self.stmts, at: from, end: to }
    }

    /// The first `kw` statement directly inside statement `i`.
    pub fn find(&self, i: u32, kw: Kw) -> Option<u32> {
        self.children(i).find(|&c| self.stmts[c as usize].kw == kw)
    }

    /// The keyword of statement `i` as written, which tells extension statements apart.
    pub fn keyword(&self, i: u32) -> &str {
        let Some(st) = self.stmts.get(i as usize) else { return "" };
        let s = self.src.as_bytes();
        let from = st.kw_at as usize;
        self.src.get(from..word_end(s, from)).unwrap_or("")
    }

    /// The argument of statement `i`, `""` if it has none. Borrowed from the source unless a quoted
    /// string needs unescaping or joining.
    pub fn arg(&self, i: u32) -> Cow<'_, str> {
        let Some(st) = self.stmts.get(i as usize) else { return Cow::Borrowed("") };
        let (a, b) = (st.arg_at as usize, st.arg_end as usize);
        match st.arg {
            Arg::None => Cow::Borrowed(""),
            Arg::Raw => Cow::Borrowed(self.src.get(a..b).unwrap_or("")),
            Arg::Cook => {
                let mut out = String::with_capacity(b.saturating_sub(a));
                cook(&self.src, a, b, &mut out);
                Cow::Owned(out)
            }
        }
    }

    /// Appends the argument of statement `i` to `out`: [`arg`](File::arg) without allocating.
    pub fn push_arg(&self, i: u32, out: &mut String) {
        let Some(st) = self.stmts.get(i as usize) else { return };
        let (a, b) = (st.arg_at as usize, st.arg_end as usize);
        match st.arg {
            Arg::None => {}
            Arg::Raw => out.push_str(self.src.get(a..b).unwrap_or("")),
            Arg::Cook => cook(&self.src, a, b, out),
        }
    }

    /// Byte offset of statement `i` in the source.
    pub fn offset(&self, i: u32) -> u32 {
        self.stmts.get(i as usize).map_or(0, |s| s.kw_at)
    }

    /// Line and column of a byte offset, both counted from 1.
    pub fn line_col(&self, offset: u32) -> (u32, u32) {
        crate::line_col(&self.src, offset as usize)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A module of nested blocks. With `traps`, it has lines that are a `}` alone where no
    /// statement ends: in strings and in comments.
    fn module(traps: bool) -> String {
        let (text, comment) = if traps { ("\n}\n", "/* a\n      }\n      */") } else { ("text", "// a") };
        let mut src = String::from("module m {\n  prefix m;\n");
        for a in 0..12 {
            src.push_str(&format!("  container c{a} {{\n    description\n      \"one\n       {text}\n       two\";\n"));
            for b in 0..6 {
                src.push_str(&format!("    list l{b} {{\n      key \"k\";\n      leaf k {{ type string; }}\n      {comment}\n      leaf v {{\n        type uint8;\n      }}\n    }}\n"));
            }
            src.push_str("  }\n");
        }
        src.push_str("}\n");
        src
    }

    #[test]
    fn a_file_read_in_pieces_is_the_file() {
        for traps in [false, true] {
            let src = module(traps);
            let whole = File::parse("m.yang", src.clone());
            assert!(whole.errors.is_empty());
            for count in 2..40 {
                // A piece that starts in a trap is detected, and the file is then parsed whole.
                match pieces(src.as_bytes(), count) {
                    Some(stmts) => assert_eq!(stmts, whole.stmts, "{count} pieces"),
                    None => assert!(traps, "{count} pieces"),
                }
            }
        }
        // A file with a syntax error is parsed whole.
        assert_eq!(pieces(b"module m {\n}\n}\nleaf x;\n}\nleaf y;\n", 2), None);
    }
}
