//! A tolerant YANG (RFC 7950) parser and schema compiler.
//!
//! [`Modules`] parses `.yang` files. [`Modules::compile`] builds an immutable [`Schema`] from the
//! modules a filter picks: groupings expanded, augments and deviations applied, types and
//! identities resolved.
//!
//! ```no_run
//! let modules = rustyang::Modules::load_dir("yang", &[])?;
//! let schema = modules.compile(|module| module == "ietf-interfaces");
//! let enabled = schema.find("/interfaces/interface/enabled").unwrap();
//! assert!(enabled.validate("true").is_ok());
//! # Ok::<(), std::io::Error>(())
//! ```
//!
//! Nothing in a module is fatal: what cannot be compiled, or breaks RFC 7950, becomes a
//! [`Diagnostic`] and the rest is compiled anyway. [`Schema::write`] and [`Schema::read`] cache a
//! compiled schema, and [`parse`] gives the statements of a file as written.

#![forbid(unsafe_code)]

mod cache;
mod compile;
mod feature;
mod modules;
pub mod parse;
mod pattern;
mod schema;
#[cfg(test)]
mod testing;
mod types;

pub use modules::Modules;
pub use schema::{Node, NodeKind, Schema};
pub use types::{BaseType, Type, ValueError};

/// A problem in a module, and where it is.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    /// Empty if the problem is of no one file.
    pub file: String,
    /// Counted from 1, as is `col`, which counts bytes.
    pub line: u32,
    pub col: u32,
    pub message: String,
}

impl std::fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}:{}:{}: {}", self.file, self.line, self.col, self.message)
    }
}

/// Line and column (both from 1) of a byte offset in a text, such as the one [`Node::source`]
/// returns.
pub fn line_col(text: &str, offset: usize) -> (u32, u32) {
    let s = text.as_bytes();
    let at = offset.min(s.len());
    let line = memchr::memchr_iter(b'\n', &s[..at]).count();
    let start = memchr::memrchr(b'\n', &s[..at]).map_or(0, |p| p + 1);
    (line as u32 + 1, (at - start) as u32 + 1)
}

/// FxHash, as in rustc. The keys are names from modules, so SipHash's resistance to chosen
/// collisions is not worth several times the cost.
#[derive(Default)]
pub(crate) struct Fx(u64);

impl Fx {
    fn add(&mut self, word: u64) {
        self.0 = (self.0.rotate_left(5) ^ word).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
}

impl std::hash::Hasher for Fx {
    fn write(&mut self, bytes: &[u8]) {
        let mut words = bytes.chunks_exact(8);
        for word in &mut words {
            let mut eight = [0; 8];
            eight.copy_from_slice(word);
            self.add(u64::from_le_bytes(eight));
        }
        // A loop rather than a copy: copying a length unknown at compile time is a memcpy call,
        // which costs more than the hash.
        let rest = words.remainder();
        if !rest.is_empty() {
            self.add(rest.iter().enumerate().fold(0, |word, (i, &byte)| word | (byte as u64) << (8 * i)));
        }
    }

    fn write_u8(&mut self, n: u8) {
        self.add(n as u64);
    }

    fn write_u32(&mut self, n: u32) {
        self.add(n as u64);
    }

    fn write_u64(&mut self, n: u64) {
        self.add(n);
    }

    fn write_usize(&mut self, n: usize) {
        self.add(n as u64);
    }

    fn finish(&self) -> u64 {
        self.0
    }
}

pub(crate) type Map<K, V> = std::collections::HashMap<K, V, std::hash::BuildHasherDefault<Fx>>;

/// "No such index": no node, no type, no enclosing statement.
pub(crate) const NONE: u32 = u32::MAX;

/// A string in a schema's text.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Str {
    pub off: u32,
    pub len: u32,
}

impl Str {
    /// Absent, as opposed to empty (`default "";`).
    pub const NONE: Str = Str { off: NONE, len: 0 };

    pub fn is_none(self) -> bool {
        self.off == NONE
    }
}
