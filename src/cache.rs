//! A compiled schema as bytes, read back much faster than compiling.
//!
//! Layout: a header (`MAGIC`, `VERSION`, four part lengths), then the nodes, the index tables and
//! types, the text, and the strings outside the text (file names, diagnostics). Little-endian.
//! Input is untrusted: every index is checked before a schema is returned.

use std::io::{self, Read, Write};
use std::thread;

use crate::pattern::Pattern;
use crate::schema::{span, NodeData, NodeKind, Schema, Span};
use crate::types::{BaseType, TypeData};
use crate::{Diagnostic, Str, NONE};

const MAGIC: &[u8; 8] = b"rustyang";
/// Bump on any change to the format: other versions are rejected.
const VERSION: u32 = 3;
/// Bytes per node.
const NODE: usize = 88;
/// Node bytes from which nodes and text are decoded on threads of their own; below it, spawning
/// costs more than it saves.
const THREADS: usize = 1 << 18;

fn invalid(what: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, what)
}

/// A little-endian writer.
#[derive(Default)]
struct Out(Vec<u8>);

impl Out {
    fn u32(&mut self, n: u32) {
        self.0.extend_from_slice(&n.to_le_bytes());
    }

    fn u64(&mut self, n: u64) {
        self.0.extend_from_slice(&n.to_le_bytes());
    }

    fn i128(&mut self, n: i128) {
        self.0.extend_from_slice(&n.to_le_bytes());
    }

    fn str(&mut self, s: Str) {
        self.u32(s.off);
        self.u32(s.len);
    }

    fn span(&mut self, s: Span) {
        self.u32(s.0);
        self.u32(s.1);
    }

    /// A length prefix.
    fn count(&mut self, n: usize) {
        self.u64(n as u64);
    }
}

fn cut_short() -> io::Error {
    invalid("the schema is cut short")
}

/// A little-endian reader.
struct In<'a>(&'a [u8]);

impl In<'_> {
    /// Reads one item of `N` bytes.
    fn item<const N: usize>(&mut self) -> io::Result<[u8; N]> {
        let bytes = self.0.get(..N).and_then(|bytes| bytes.try_into().ok()).ok_or_else(cut_short)?;
        self.0 = &self.0[N..];
        Ok(bytes)
    }

    fn u64(&mut self) -> io::Result<u64> {
        self.item().map(u64::from_le_bytes)
    }

    /// Reads `count` items of `N` bytes each. A count larger than the remaining input is rejected
    /// before allocating.
    fn items<T, const N: usize>(&mut self, count: u64, mut item: impl FnMut(&[u8; N]) -> io::Result<T>) -> io::Result<Vec<T>> {
        let len = usize::try_from(count).ok().and_then(|count| count.checked_mul(N)).filter(|&len| len <= self.0.len()).ok_or_else(cut_short)?;
        let (bytes, rest) = self.0.split_at(len);
        self.0 = rest;
        let mut items = Vec::with_capacity(len / N);
        for bytes in bytes.chunks_exact(N) {
            items.push(item(bytes.try_into().map_err(|_| cut_short())?)?);
        }
        Ok(items)
    }

    /// Reads a length prefix and that many items.
    fn list<T, const N: usize>(&mut self, item: impl FnMut(&[u8; N]) -> io::Result<T>) -> io::Result<Vec<T>> {
        let count = self.u64()?;
        self.items(count, item)
    }
}

/// The little-endian `u32` at byte `at`.
fn u32_at(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes([bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]])
}

fn u64_at(bytes: &[u8], at: usize) -> u64 {
    u32_at(bytes, at) as u64 | (u32_at(bytes, at + 4) as u64) << 32
}

fn str_at(bytes: &[u8], at: usize) -> Str {
    Str { off: u32_at(bytes, at), len: u32_at(bytes, at + 4) }
}

fn span_at(bytes: &[u8], at: usize) -> Span {
    (u32_at(bytes, at), u32_at(bytes, at + 4))
}

/// Reads a part of `len` bytes. A length that cannot be allocated is an error, not an abort.
fn part(input: &mut impl Read, len: u64) -> io::Result<Vec<u8>> {
    let mut bytes = Vec::new();
    let size = usize::try_from(len).map_err(|_| invalid("the schema is too large"))?;
    bytes.try_reserve_exact(size).map_err(|_| invalid("the schema is too large"))?;
    input.take(len).read_to_end(&mut bytes)?;
    if bytes.len() != size {
        return Err(io::ErrorKind::UnexpectedEof.into());
    }
    Ok(bytes)
}

/// Decodes a node.
fn node(b: &[u8; NODE]) -> io::Result<NodeData> {
    let packed = u32_at(b, 84);
    let kind = *NodeKind::ALL.get((packed >> 16) as usize & 0xff).ok_or_else(|| invalid("the schema has a node of no kind"))?;
    Ok(NodeData {
        name: str_at(b, 0),
        desc: str_at(b, 8),
        units: str_at(b, 16),
        parent: u32_at(b, 24),
        ty: u32_at(b, 28),
        leafref: u32_at(b, 32),
        kids: span_at(b, 36),
        data: span_at(b, 44),
        keys: span_at(b, 52),
        defaults: span_at(b, 60),
        others: span_at(b, 68),
        source: span_at(b, 76),
        module: packed as u16,
        kind,
        flags: (packed >> 24) as u8,
    })
}

/// Decodes everything but the nodes and the text, which are left empty.
fn tables(numbers: &[u8], strings: &str) -> io::Result<Schema> {
    let mut n = In(numbers);
    let id = |b: &[u8; 4]| Ok(u32::from_le_bytes(*b));
    let (kids, data, keys) = (n.list(id)?, n.list(id)?, n.list(id)?);
    let data_keys = n.list(|b: &[u8; 8]| Ok(u64::from_le_bytes(*b)))?;
    let string = |b: &[u8; 8]| Ok(str_at(b, 0));
    let defaults = n.list(string)?;
    let pair = |b: &[u8; 16]| Ok((str_at(b, 0), str_at(b, 8)));
    let (others, modules) = (n.list(pair)?, n.list(pair)?);
    let patterns = n.list(|b: &[u8; 12]| Ok(Pattern::new(str_at(b, 0), u32_at(b, 8) != 0)))?;
    let count = n.u64()?;
    // A type is at least 84 bytes, which bounds the capacity a false count can claim.
    let mut types = Vec::with_capacity(count.min(n.0.len() as u64 / 84) as usize);
    for _ in 0..count {
        let b = &n.item::<84>()?;
        let packed = u32_at(b, 32);
        let base = *BaseType::ALL.get(packed as usize & 0xff).ok_or_else(|| invalid("the schema has a type of no kind"))?;
        let count = |list: usize| u64_at(b, 36 + 8 * list);
        let i128_at = |b: &[u8; 32], at: usize| (u64_at(b, at) as u128 | (u64_at(b, at + 8) as u128) << 64) as i128;
        types.push(TypeData {
            name: str_at(b, 0),
            path: str_at(b, 8),
            default: str_at(b, 16),
            units: str_at(b, 24),
            base,
            fraction_digits: (packed >> 8) as u8,
            range: n.items(count(0), |b: &[u8; 32]| Ok((i128_at(b, 0), i128_at(b, 16))))?,
            length: n.items(count(1), |b: &[u8; 16]| Ok((u64_at(b, 0), u64_at(b, 8))))?,
            names: n.items(count(2), string)?,
            values: n.items(count(3), |b: &[u8; 8]| Ok(u64_at(b, 0) as i64))?,
            patterns: n.items(count(4), id)?,
            members: n.items(count(5), id)?,
        });
    }
    // A string is the next `len` bytes of the strings.
    let mut rest = strings;
    let mut string = |len: u64| {
        let len = usize::try_from(len).ok().filter(|&len| rest.is_char_boundary(len)).ok_or_else(cut_short)?;
        let (s, after) = rest.split_at(len);
        rest = after;
        Ok::<String, io::Error>(s.to_string())
    };
    let files = n.list(|b: &[u8; 8]| string(u64_at(b, 0)))?;
    let diags = n.list(|b: &[u8; 24]| Ok(Diagnostic { file: string(u64_at(b, 0))?, message: string(u64_at(b, 8))?, line: u32_at(b, 16), col: u32_at(b, 20) }))?;

    Ok(Schema { nodes: Vec::new(), text: String::new(), kids, data, data_keys, keys, defaults, types, patterns, others, files, modules, diags })
}

impl Schema {
    /// Writes the schema for [`read`](Schema::read) to load later, without the modules.
    ///
    /// The bytes do not record which modules or features they were compiled from: the caller
    /// decides when to recompile. Two compiles of the same modules may differ in bytes, as the
    /// order of types and text depends on thread scheduling.
    pub fn write(&self, out: &mut impl Write) -> io::Result<()> {
        let mut nodes = Out(Vec::with_capacity(self.nodes.len() * NODE));
        for d in &self.nodes {
            nodes.str(d.name);
            nodes.str(d.desc);
            nodes.str(d.units);
            nodes.u32(d.parent);
            nodes.u32(d.ty);
            nodes.u32(d.leafref);
            for s in [d.kids, d.data, d.keys, d.defaults, d.others, d.source] {
                nodes.span(s);
            }
            nodes.u32(d.module as u32 | (d.kind as u32) << 16 | (d.flags as u32) << 24);
        }
        let mut n = Out::default();
        for ids in [&self.kids, &self.data, &self.keys] {
            n.count(ids.len());
            ids.iter().for_each(|&id| n.u32(id));
        }
        n.count(self.data_keys.len());
        self.data_keys.iter().for_each(|&key| n.u64(key));
        n.count(self.defaults.len());
        self.defaults.iter().for_each(|&s| n.str(s));
        for pairs in [&self.others, &self.modules] {
            n.count(pairs.len());
            for &(a, b) in pairs {
                n.str(a);
                n.str(b);
            }
        }
        n.count(self.patterns.len());
        for p in &self.patterns {
            n.str(p.src);
            n.u32(p.invert as u32);
        }
        n.count(self.types.len());
        for t in &self.types {
            for s in [t.name, t.path, t.default, t.units] {
                n.str(s);
            }
            n.u32(t.base as u32 | (t.fraction_digits as u32) << 8);
            for count in [t.range.len(), t.length.len(), t.names.len(), t.values.len(), t.patterns.len(), t.members.len()] {
                n.count(count);
            }
            for &(low, high) in &t.range {
                n.i128(low);
                n.i128(high);
            }
            for &(low, high) in &t.length {
                n.u64(low);
                n.u64(high);
            }
            t.names.iter().for_each(|&s| n.str(s));
            t.values.iter().for_each(|&v| n.u64(v as u64));
            t.patterns.iter().chain(&t.members).for_each(|&id| n.u32(id));
        }
        // Strings outside the text are concatenated; their lengths go with the numbers.
        let mut strings = String::new();
        n.count(self.files.len());
        for file in &self.files {
            n.count(file.len());
            strings.push_str(file);
        }
        n.count(self.diags.len());
        for d in &self.diags {
            n.count(d.file.len());
            n.count(d.message.len());
            n.u32(d.line);
            n.u32(d.col);
            strings.push_str(&d.file);
            strings.push_str(&d.message);
        }

        out.write_all(MAGIC)?;
        out.write_all(&VERSION.to_le_bytes())?;
        for len in [nodes.0.len(), n.0.len(), self.text.len(), strings.len()] {
            out.write_all(&(len as u64).to_le_bytes())?;
        }
        out.write_all(&nodes.0)?;
        out.write_all(&n.0)?;
        out.write_all(self.text.as_bytes())?;
        out.write_all(strings.as_bytes())
    }

    /// Reads a schema that [`write`](Schema::write) wrote. Bytes of another version, truncated or
    /// inconsistent give `InvalidData` or `UnexpectedEof`: compile again.
    ///
    /// A schema that is returned is safe to use whatever the bytes were: every index is in range
    /// and every walk ends. That it is the schema that was written is not checked; a file that may
    /// be altered needs a checksum of its own.
    pub fn read(input: &mut impl Read) -> io::Result<Schema> {
        let mut head = [0; 44];
        input.read_exact(&mut head)?;
        if head[..8] != MAGIC[..] || u32_at(&head, 8) != VERSION {
            return Err(invalid("not a schema that this version of rustyang wrote"));
        }
        let mut parts = [12, 20, 28, 36].map(|at| u64_at(&head, at)).into_iter();
        let mut part = || part(input, parts.next().unwrap_or(0));
        let (nodes, numbers, text, strings) = (part()?, part()?, part()?, part()?);
        let utf8 = |bytes| String::from_utf8(bytes).map_err(|_| invalid("the schema has text that is not UTF-8"));
        let strings = utf8(strings)?;
        if nodes.len() % NODE != 0 {
            return Err(cut_short());
        }
        let read_nodes = || In(&nodes).items((nodes.len() / NODE) as u64, node);
        let (nodes, text, tables) = if nodes.len() < THREADS {
            (read_nodes(), utf8(text), tables(&numbers, &strings))
        } else {
            thread::scope(|scope| {
                let (nodes, text) = (scope.spawn(read_nodes), scope.spawn(|| utf8(text)));
                let tables = tables(&numbers, &strings);
                (nodes.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic)), text.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic)), tables)
            })
        };
        let schema = Schema { nodes: nodes?, text: text?, ..tables? };
        if schema.holds() {
            Ok(schema)
        } else {
            Err(invalid("the schema does not hold together"))
        }
    }

    /// Whether the schema is safe to walk: node, type and pattern indices are in range, and the
    /// nodes form a tree by parent, by children and by data children.
    fn holds(&self) -> bool {
        let count = self.nodes.len();
        let valid = |id: u32| (id as usize) < count;
        let through = |id: u32| matches!(self.nodes[id as usize].kind, NodeKind::Choice | NodeKind::Case);
        // Nodes do not share data children, so their spans cannot total more than `data`.
        let listed: u64 = self.nodes.iter().map(|d| d.data.1 as u64).sum();
        if count == 0 || count >= NONE as usize || self.nodes[0].parent != NONE || listed > self.data.len() as u64 {
            return false;
        }
        if self.data.len() != self.data_keys.len() || !self.keys.iter().all(|&id| valid(id)) {
            return false;
        }
        // The node each node is a data child of: its nearest ancestor that is not a choice or case.
        // Parents precede children, which rules out cycles.
        let mut above = vec![NONE; count];
        for (i, d) in self.nodes.iter().enumerate().skip(1) {
            if d.parent >= i as u32 {
                return false;
            }
            above[i] = if through(d.parent) { above[d.parent as usize] } else { d.parent };
        }
        // The parent that last listed each node as a child, and as a data child. A node listed
        // twice would make walks revisit its subtree.
        let mut met = vec![(NONE, NONE); count];
        for (i, d) in self.nodes.iter().enumerate() {
            let id = i as u32;
            let own = if through(id) { above[i] } else { id };
            let kids = span(&self.kids, d.kids).iter().all(|&kid| valid(kid) && self.nodes[kid as usize].parent == id && std::mem::replace(&mut met[kid as usize].0, id) != id);
            let data = span(&self.data, d.data).iter().all(|&below| {
                valid(below) && self.nodes[below as usize].kind.is_data() && above[below as usize] == own && std::mem::replace(&mut met[below as usize].1, id) != id
            });
            if !kids || !data || (d.ty != NONE && d.ty as usize >= self.types.len()) || (d.leafref != NONE && !valid(d.leafref)) {
                return false;
            }
        }
        self.types.iter().enumerate().all(|(i, t)| {
            // A union in a union would make checking a value recurse, as deep as the bytes say.
            let member = |m: u32| (m as usize) < i && self.types[m as usize].base != BaseType::Union;
            // More than 18 fraction digits overflow the decimal arithmetic.
            t.fraction_digits <= 18 && t.members.iter().all(|&m| member(m)) && t.patterns.iter().all(|&p| (p as usize) < self.patterns.len())
        })
    }
}

#[cfg(test)]
mod tests {
    use super::{u32_at, u64_at, NODE, THREADS};
    use crate::testing::{describe, MODULES};
    use crate::{BaseType, Modules, NodeKind, Schema};

    #[test]
    fn kinds_are_read_as_they_are_written() {
        assert!(NodeKind::ALL.iter().enumerate().all(|(i, &kind)| kind as usize == i));
        assert!(BaseType::ALL.iter().enumerate().all(|(i, &base)| base as usize == i));
    }

    #[test]
    fn a_schema_that_is_read_is_the_one_that_was_written() {
        let schema = Modules::from_sources(MODULES).compile(|_| true);
        assert!(schema.len() > 70 && schema.diagnostics().len() == 3, "{}", describe(&schema));
        let mut bytes = Vec::new();
        schema.write(&mut bytes).unwrap();
        let read = Schema::read(&mut bytes.as_slice()).unwrap();
        assert_eq!(describe(&read), describe(&schema));

        // Not a tree: a node listed twice under the root, and a node below `system` listed as a
        // data child of the root.
        let kids = 44 + NODE * schema.len();
        let data = kids + 8 + 4 * u64_at(&bytes, kids) as usize;
        let refused = |at: usize, id: u32| {
            let mut bytes = bytes.clone();
            bytes[at..at + 4].copy_from_slice(&id.to_le_bytes());
            Schema::read(&mut bytes.as_slice()).is_err()
        };
        let first = schema.root().schema_children().next().unwrap().id();
        assert_eq!(u32_at(&bytes, kids + 8), first);
        assert!(refused(kids + 12, first));
        assert!(refused(data + 8, schema.find("/system/id").unwrap().id()));

        // A union in a union, which a compile never makes.
        let mut nested = Schema::read(&mut bytes.as_slice()).unwrap();
        let union = nested.types.iter().rposition(|t| t.base == BaseType::Union).unwrap();
        let first = nested.types.iter().position(|t| t.base == BaseType::Union).unwrap();
        assert!(nested.holds() && first < union);
        nested.types[union].members.push(first as u32);
        assert!(!nested.holds());

        // Large enough to be decoded on several threads.
        let leaves: String = (0..2 * THREADS / NODE).map(|i| format!("leaf l{i} {{ type int8; }} ")).collect();
        let large = format!("module large {{ namespace \"urn:large\"; prefix l; {leaves}}}");
        let large = Modules::from_sources(&[("large.yang", &large)]).compile(|_| true);
        let mut written = Vec::new();
        large.write(&mut written).unwrap();
        assert_eq!(describe(&Schema::read(&mut written.as_slice()).unwrap()), describe(&large));
        assert!(Schema::read(&mut &written[..written.len() - 1]).is_err());

        // Truncated anywhere, it is rejected.
        for len in 0..bytes.len() {
            assert!(Schema::read(&mut &bytes[..len]).is_err(), "{len} bytes of {}", bytes.len());
        }
        // With any byte flipped it is rejected or still safe to use: `describe` visits every node
        // and type, looks up every child and validates values.
        let mut refused = 0;
        for at in 0..bytes.len() {
            let mut changed = bytes.clone();
            changed[at] ^= [0x01, 0x80, 0xff][at % 3];
            match Schema::read(&mut changed.as_slice()) {
                Ok(schema) => drop(describe(&schema)),
                Err(_) => refused += 1,
            }
        }
        assert!(refused > bytes.len() / 16, "{refused} of {}", bytes.len());
    }
}
