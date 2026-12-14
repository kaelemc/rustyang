//! Compiled types and checking a value against one.

use std::fmt;

use crate::schema::{text_of, Schema};
use crate::Str;

/// The built-in type a type resolves to.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum BaseType {
    Binary,
    Bits,
    Boolean,
    Decimal64,
    Empty,
    Enumeration,
    IdentityRef,
    InstanceIdentifier,
    Int8,
    Int16,
    Int32,
    Int64,
    LeafRef,
    String,
    Uint8,
    Uint16,
    Uint32,
    Uint64,
    Union,
}

impl BaseType {
    /// Every base type, in declaration order: the cache stores one as its index.
    pub(crate) const ALL: [BaseType; 19] = [
        BaseType::Binary,
        BaseType::Bits,
        BaseType::Boolean,
        BaseType::Decimal64,
        BaseType::Empty,
        BaseType::Enumeration,
        BaseType::IdentityRef,
        BaseType::InstanceIdentifier,
        BaseType::Int8,
        BaseType::Int16,
        BaseType::Int32,
        BaseType::Int64,
        BaseType::LeafRef,
        BaseType::String,
        BaseType::Uint8,
        BaseType::Uint16,
        BaseType::Uint32,
        BaseType::Uint64,
        BaseType::Union,
    ];

    pub fn from_name(name: &str) -> Option<BaseType> {
        Some(match name {
            "binary" => BaseType::Binary,
            "bits" => BaseType::Bits,
            "boolean" => BaseType::Boolean,
            "decimal64" => BaseType::Decimal64,
            "empty" => BaseType::Empty,
            "enumeration" => BaseType::Enumeration,
            "identityref" => BaseType::IdentityRef,
            "instance-identifier" => BaseType::InstanceIdentifier,
            "int8" => BaseType::Int8,
            "int16" => BaseType::Int16,
            "int32" => BaseType::Int32,
            "int64" => BaseType::Int64,
            "leafref" => BaseType::LeafRef,
            "string" => BaseType::String,
            "uint8" => BaseType::Uint8,
            "uint16" => BaseType::Uint16,
            "uint32" => BaseType::Uint32,
            "uint64" => BaseType::Uint64,
            "union" => BaseType::Union,
            _ => return None,
        })
    }

    /// The YANG name of the type.
    pub fn name(self) -> &'static str {
        match self {
            BaseType::Binary => "binary",
            BaseType::Bits => "bits",
            BaseType::Boolean => "boolean",
            BaseType::Decimal64 => "decimal64",
            BaseType::Empty => "empty",
            BaseType::Enumeration => "enumeration",
            BaseType::IdentityRef => "identityref",
            BaseType::InstanceIdentifier => "instance-identifier",
            BaseType::Int8 => "int8",
            BaseType::Int16 => "int16",
            BaseType::Int32 => "int32",
            BaseType::Int64 => "int64",
            BaseType::LeafRef => "leafref",
            BaseType::String => "string",
            BaseType::Uint8 => "uint8",
            BaseType::Uint16 => "uint16",
            BaseType::Uint32 => "uint32",
            BaseType::Uint64 => "uint64",
            BaseType::Union => "union",
        }
    }

    /// The bounds of an integer type.
    pub(crate) fn int_range(self) -> Option<(i128, i128)> {
        Some(match self {
            BaseType::Int8 => (i8::MIN as i128, i8::MAX as i128),
            BaseType::Int16 => (i16::MIN as i128, i16::MAX as i128),
            BaseType::Int32 => (i32::MIN as i128, i32::MAX as i128),
            BaseType::Int64 => (i64::MIN as i128, i64::MAX as i128),
            BaseType::Uint8 => (0, u8::MAX as i128),
            BaseType::Uint16 => (0, u16::MAX as i128),
            BaseType::Uint32 => (0, u32::MAX as i128),
            BaseType::Uint64 => (0, u64::MAX as i128),
            _ => return None,
        })
    }
}

/// A type with its typedef chain folded in. Equal types are stored once.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub(crate) struct TypeData {
    /// The typedef's name, or the built-in type's.
    pub name: Str,
    pub base: BaseType,
    pub fraction_digits: u8,
    /// Allowed values of a number; a decimal64 is counted in units of its last fraction digit.
    pub range: Vec<(i128, i128)>,
    pub length: Vec<(u64, u64)>,
    /// Indices into the schema's patterns. All must hold.
    pub patterns: Vec<u32>,
    /// Enum names, bit names, or the identities an identityref accepts.
    pub names: Vec<Str>,
    /// The value of each enum name, the position of each bit.
    pub values: Vec<i64>,
    /// The types of a union, none of them a union.
    pub members: Vec<u32>,
    /// A leafref's path, without whitespace.
    pub path: Str,
    pub default: Str,
    pub units: Str,
}

impl TypeData {
    pub(crate) fn new(name: Str, base: BaseType) -> TypeData {
        TypeData {
            name,
            base,
            fraction_digits: 0,
            range: Vec::new(),
            length: Vec::new(),
            patterns: Vec::new(),
            names: Vec::new(),
            values: Vec::new(),
            members: Vec::new(),
            path: Str::NONE,
            default: Str::NONE,
            units: Str::NONE,
        }
    }
}

/// Why a value does not fit a type. Allocation-free; the [`Type`] says what it would have accepted.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ValueError {
    NotBoolean,
    NotInteger,
    NotDecimal,
    NotBase64,
    OutOfRange,
    BadLength,
    PatternMismatch,
    NotInEnum,
    UnknownBit,
    UnknownIdentity,
    /// The type is `empty` and takes no value.
    HasValue,
    NoUnionMember,
}

impl fmt::Display for ValueError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            ValueError::NotBoolean => "expected 'true' or 'false'",
            ValueError::NotInteger => "not an integer",
            ValueError::NotDecimal => "not a decimal number, or too many fraction digits",
            ValueError::NotBase64 => "not base64",
            ValueError::OutOfRange => "out of range",
            ValueError::BadLength => "length is out of range",
            ValueError::PatternMismatch => "does not match the pattern",
            ValueError::NotInEnum => "not one of the allowed values",
            ValueError::UnknownBit => "unknown bit",
            ValueError::UnknownIdentity => "unknown identity",
            ValueError::HasValue => "type 'empty' takes no value",
            ValueError::NoUnionMember => "matches no type of the union",
        })
    }
}

impl std::error::Error for ValueError {}

/// Parses a decimal scaled by its fraction digits: "2.5" with two digits is 250.
pub(crate) fn parse_decimal(v: &str, fraction_digits: u8) -> Option<i128> {
    let (negative, body) = match *v.as_bytes().first()? {
        b'-' => (true, &v[1..]),
        b'+' => (false, &v[1..]),
        _ => (false, v),
    };
    let (int, frac) = match body.split_once('.') {
        Some((int, frac)) if !frac.is_empty() => (int, frac),
        Some(_) => return None,
        None => (body, ""),
    };
    let digits = |s: &str| s.bytes().all(|b| b.is_ascii_digit());
    if int.is_empty() || int.len() > 19 || !digits(int) || !digits(frac) || frac.len() > fraction_digits as usize {
        return None;
    }
    let mut n: i128 = int.parse().ok()?;
    for i in 0..fraction_digits as usize {
        n = n * 10 + frac.as_bytes().get(i).map_or(0, |b| (b - b'0') as i128);
    }
    Some(if negative { -n } else { n })
}

/// Parses a `range` or `length` argument such as "1..10 | 20 | 30..max", where `min` and `max` are
/// the `limits` of the type being restricted. Adjacent parts are merged: "0 | 1..10" is 0..10.
pub(crate) fn parse_ranges(expr: &str, limits: (i128, i128), number: impl Fn(&str) -> Option<i128>) -> Option<Vec<(i128, i128)>> {
    let bound = |s: &str| match s.trim() {
        "min" => Some(limits.0),
        "max" => Some(limits.1),
        s => number(s),
    };
    let mut out = Vec::new();
    for part in expr.split('|') {
        let (low, high) = part.split_once("..").unwrap_or((part, part));
        out.push((bound(low)?, bound(high)?));
    }
    out.sort_unstable();
    let mut merged: Vec<(i128, i128)> = Vec::with_capacity(out.len());
    for (low, high) in out {
        match merged.last_mut() {
            Some(last) if low <= last.1.saturating_add(1) => last.1 = last.1.max(high),
            _ => merged.push((low, high)),
        }
    }
    Some(merged)
}

/// The number of octets a base64 text (RFC 4648, section 4) encodes; `None` if it is not base64.
/// Whitespace is skipped, as long values are wrapped.
fn base64_octets(value: &str) -> Option<u64> {
    let (mut digits, mut padding) = (0u64, 0u64);
    for byte in value.bytes() {
        match byte {
            b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'+' | b'/' if padding == 0 => digits += 1,
            b'=' if padding < 2 => padding += 1,
            b' ' | b'\t' | b'\n' | b'\r' => {}
            _ => return None,
        }
    }
    // Four digits are three octets; the last four may end in one or two `=` for one or two fewer.
    ((digits + padding) % 4 == 0).then_some(digits * 3 / 4)
}

/// A type of a [`Schema`].
#[derive(Clone, Copy)]
pub struct Type<'a> {
    pub(crate) schema: &'a Schema,
    pub(crate) id: u32,
}

impl fmt::Debug for Type<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?} {}", self.base(), self.name())
    }
}

impl<'a> Type<'a> {
    fn data(&self) -> &'a TypeData {
        &self.schema.types[self.id as usize]
    }

    fn text(&self, s: Str) -> &'a str {
        text_of(&self.schema.text, s)
    }

    /// The typedef's name (without prefix), or the built-in type's when there is no typedef.
    pub fn name(&self) -> &'a str {
        self.text(self.data().name)
    }

    pub fn base(&self) -> BaseType {
        self.data().base
    }

    /// Enum or bit names in definition order; for an identityref, the identities it accepts (those
    /// derived from its base), sorted.
    pub fn names(&self) -> impl Iterator<Item = &'a str> + 'a {
        let schema = self.schema;
        self.data().names.iter().map(move |&s| text_of(&schema.text, s))
    }

    /// The names of an enumeration with their values, or of bits with their positions.
    pub fn enums(&self) -> impl Iterator<Item = (&'a str, i64)> + 'a {
        self.names().zip(self.data().values.iter().copied())
    }

    /// The types of a union, each once. None is a union: one inside another gives its types in
    /// its place.
    pub fn members(&self) -> impl Iterator<Item = Type<'a>> + 'a {
        let schema = self.schema;
        self.data().members.iter().map(move |&id| Type { schema, id })
    }

    /// The values a number may have, ascending; never empty for an integer. A decimal64 is scaled
    /// by its fraction digits: 2.50 is 250.
    pub fn range(&self) -> &'a [(i128, i128)] {
        &self.data().range
    }

    /// The lengths a string (in characters) or a binary (in octets) may have; empty if
    /// unrestricted.
    pub fn length(&self) -> &'a [(u64, u64)] {
        &self.data().length
    }

    /// The XSD patterns of a string, from every typedef in the chain.
    pub fn patterns(&self) -> impl Iterator<Item = &'a str> + 'a {
        let schema = self.schema;
        self.data().patterns.iter().map(move |&p| text_of(&schema.text, schema.patterns[p as usize].src))
    }

    pub fn fraction_digits(&self) -> u8 {
        self.data().fraction_digits
    }

    /// The path of a leafref, with whitespace removed and each prefix replaced by its module's
    /// name: `/ietf-interfaces:interfaces/ietf-interfaces:interface/ietf-interfaces:name`. An
    /// unprefixed step belongs to the module of the leaf that has the type.
    pub fn leafref_path(&self) -> Option<&'a str> {
        let path = self.data().path;
        (!path.is_none()).then(|| self.text(path))
    }

    /// The default a typedef gives.
    pub fn default(&self) -> Option<&'a str> {
        let default = self.data().default;
        (!default.is_none()).then(|| self.text(default))
    }

    /// Checks the length of a string, in characters.
    fn check_length(&self, value: &str) -> Result<(), ValueError> {
        let length = &self.data().length;
        if length.is_empty() {
            return Ok(());
        }
        let len = value.chars().count() as u64;
        match length.iter().any(|&(low, high)| low <= len && len <= high) {
            true => Ok(()),
            false => Err(ValueError::BadLength),
        }
    }

    /// Checks a default as written in a module, where an integer may be hexadecimal or octal.
    pub(crate) fn validate_default(&self, value: &str) -> Result<(), ValueError> {
        let t = self.data();
        match t.base {
            // ponytail: patterns are not run on string defaults, as compiling every regex would
            // dominate compile time. Run them here if such defaults must be reported.
            BaseType::String => self.check_length(value),
            BaseType::Union => match self.members().any(|m| m.validate_default(value).is_ok()) {
                true => Ok(()),
                false => Err(ValueError::NoUnionMember),
            },
            base if base.int_range().is_some() => self.validate(value).or_else(|why| other_radix(value).map_or(Err(why), |n| in_range(n, &t.range))),
            _ => self.validate(value),
        }
    }

    /// Checks a value as written in a config, without quotes.
    ///
    /// Leafrefs and instance-identifiers accept anything: a type does not know where it is used, so
    /// [`Node::validate`](crate::Node::validate) resolves leafrefs. A pattern `regex` cannot run
    /// accepts anything. An identity's prefix is ignored, as its meaning depends on the encoding.
    pub fn validate(&self, value: &str) -> Result<(), ValueError> {
        let t = self.data();
        match t.base {
            BaseType::Boolean => match value {
                "true" | "false" => Ok(()),
                _ => Err(ValueError::NotBoolean),
            },
            BaseType::Empty => match value {
                "" => Ok(()),
                _ => Err(ValueError::HasValue),
            },
            BaseType::Int8
            | BaseType::Int16
            | BaseType::Int32
            | BaseType::Int64
            | BaseType::Uint8
            | BaseType::Uint16
            | BaseType::Uint32
            | BaseType::Uint64 => {
                let digits = value.strip_prefix(|c: char| c == '+' || c == '-').unwrap_or(value);
                if digits.is_empty() || digits.len() > 20 || !digits.bytes().all(|b| b.is_ascii_digit()) {
                    return Err(ValueError::NotInteger);
                }
                let n: i128 = value.parse().map_err(|_| ValueError::NotInteger)?;
                in_range(n, &t.range)
            }
            BaseType::Decimal64 => {
                let n = parse_decimal(value, t.fraction_digits).ok_or(ValueError::NotDecimal)?;
                if t.range.is_empty() && n >= i64::MIN as i128 && n <= i64::MAX as i128 {
                    return Ok(());
                }
                in_range(n, &t.range)
            }
            BaseType::String => {
                self.check_length(value)?;
                for &p in &t.patterns {
                    let pattern = &self.schema.patterns[p as usize];
                    if !pattern.accepts(self.text(pattern.src), value) {
                        return Err(ValueError::PatternMismatch);
                    }
                }
                Ok(())
            }
            BaseType::Enumeration => match t.names.iter().any(|&n| self.text(n) == value) {
                true => Ok(()),
                false => Err(ValueError::NotInEnum),
            },
            BaseType::Bits => match value.split_whitespace().all(|bit| t.names.iter().any(|&n| self.text(n) == bit)) {
                true => Ok(()),
                false => Err(ValueError::UnknownBit),
            },
            BaseType::IdentityRef => {
                // A config may name the identity's module in front: `oc-types:IPV4`.
                let local = value.rsplit(':').next().unwrap_or(value);
                match t.names.is_empty() || t.names.binary_search_by(|&n| self.text(n).cmp(local)).is_ok() {
                    true => Ok(()),
                    false => Err(ValueError::UnknownIdentity),
                }
            }
            BaseType::Union => match self.members().any(|m| m.validate(value).is_ok()) {
                true => Ok(()),
                false => Err(ValueError::NoUnionMember),
            },
            // A binary's length is in decoded octets.
            BaseType::Binary => match base64_octets(value) {
                Some(octets) if t.length.is_empty() || t.length.iter().any(|&(low, high)| low <= octets && octets <= high) => Ok(()),
                Some(_) => Err(ValueError::BadLength),
                None => Err(ValueError::NotBase64),
            },
            BaseType::LeafRef | BaseType::InstanceIdentifier => Ok(()),
        }
    }
}

/// A hexadecimal (`0x1f`) or octal (`017`) integer, optionally signed, which only a default may use
/// (RFC 7950, 9.2.1).
fn other_radix(value: &str) -> Option<i128> {
    let (sign, digits) = match value.strip_prefix('-') {
        Some(digits) => (-1, digits),
        None => (1, value.strip_prefix('+').unwrap_or(value)),
    };
    let (radix, digits) = match digits.strip_prefix("0x").or_else(|| digits.strip_prefix("0X")) {
        Some(hex) => (16, hex),
        None => (8, digits.strip_prefix('0')?),
    };
    // The sign is already stripped; `from_str_radix` would accept a second one.
    let plain = !digits.is_empty() && digits.len() <= 24 && digits.bytes().all(|b| b.is_ascii_hexdigit());
    i128::from_str_radix(digits, radix).ok().filter(|_| plain).map(|n| sign * n)
}

fn in_range(n: i128, range: &[(i128, i128)]) -> Result<(), ValueError> {
    match range.iter().any(|&(low, high)| low <= n && n <= high) {
        true => Ok(()),
        false => Err(ValueError::OutOfRange),
    }
}
