//! YANG `pattern`: XSD regular expressions, run by the `regex` crate.

use std::sync::OnceLock;

use regex::Regex;

use crate::Str;

/// A pattern of a schema, shared by the types that use it. Translated and compiled on first use.
pub(crate) struct Pattern {
    pub src: Str,
    /// `modifier invert-match`: the value must not match.
    pub invert: bool,
    re: OnceLock<Option<Regex>>,
}

impl Pattern {
    pub(crate) fn new(src: Str, invert: bool) -> Pattern {
        Pattern { src, invert, re: OnceLock::new() }
    }

    /// The compiled pattern, given its source. `None` if `regex` cannot run it.
    pub(crate) fn regex(&self, src: &str) -> Option<&Regex> {
        self.re.get_or_init(|| Regex::new(&translate(src)).ok()).as_ref()
    }

    /// Whether a value satisfies the pattern. An unsupported pattern accepts anything: rejecting a
    /// good value is worse than missing a bad one.
    pub(crate) fn accepts(&self, src: &str, value: &str) -> bool {
        match self.regex(src) {
            Some(re) => re.is_match(value) != self.invert,
            None => true,
        }
    }
}

/// Rewrites an XSD regular expression for the `regex` crate. XSD matches the whole value, has class
/// subtraction (`[a-z-[aeiou]]`), escapes of its own (`\i`, `\c`, `\p{IsBasicLatin}`) and a
/// narrower `.`, `\s` and `\w`. It has no anchors, but modules use `^` and `$` as such, so they
/// stay anchors at the start or end of the pattern or of an alternative.
pub(crate) fn translate(xsd: &str) -> String {
    let p: Vec<char> = xsd.chars().collect();
    let mut out = String::with_capacity(xsd.len() + 8);
    out.push_str("^(?:");
    let mut class = 0; // how deep in `[`
    let mut i = 0;
    while i < p.len() {
        let c = p[i];
        i += 1;
        match c {
            '\\' if i < p.len() => {
                let e = p[i];
                i += 1;
                match e {
                    's' => out.push_str("[ \\t\\n\\r]"),
                    'S' => out.push_str("[^ \\t\\n\\r]"),
                    'w' => out.push_str("[^\\p{P}\\p{Z}\\p{C}]"),
                    'W' => out.push_str("[\\p{P}\\p{Z}\\p{C}]"),
                    'i' => out.push_str("[\\p{L}_:]"),
                    'I' => out.push_str("[^\\p{L}_:]"),
                    'c' => out.push_str("[\\p{L}\\p{N}\\p{M}._:\\-]"),
                    'C' => out.push_str("[^\\p{L}\\p{N}\\p{M}._:\\-]"),
                    'p' | 'P' => {
                        // `regex` has no Unicode block names.
                        let name: String = p[i..].iter().take_while(|&&c| c != '}').collect();
                        let block = match name.as_str() {
                            "{IsBasicLatin" => Some("\\x00-\\x7F"),
                            "{IsLatin-1Supplement" => Some("\\x{80}-\\x{FF}"),
                            _ => None,
                        };
                        match block {
                            Some(chars) => {
                                out.push_str(if e == 'p' { "[" } else { "[^" });
                                out.push_str(chars);
                                out.push(']');
                                i += name.chars().count() + 1;
                            }
                            None => {
                                out.push('\\');
                                out.push(e);
                            }
                        }
                    }
                    _ => {
                        out.push('\\');
                        out.push(e);
                    }
                }
            }
            '[' => {
                // `[a-z-[aeiou]]` is `[a-z--[aeiou]]` for `regex`.
                if class > 0 && out.ends_with('-') {
                    out.push('-');
                }
                class += 1;
                out.push('[');
                if p.get(i) == Some(&'^') {
                    out.push('^');
                    i += 1;
                }
            }
            ']' if class > 0 => {
                class -= 1;
                out.push(']');
            }
            // `&&` and `~~` are set operators in a class for `regex`, plain characters in XSD.
            '&' | '~' if class > 0 => {
                out.push('\\');
                out.push(c);
            }
            '^' if class == 0 => {
                let anchor = i == 1 || matches!(p[i - 2], '(' | '|');
                out.push_str(if anchor { "^" } else { "\\^" });
            }
            '$' if class == 0 => {
                let anchor = i == p.len() || matches!(p[i], ')' | '|');
                out.push_str(if anchor { "$" } else { "\\$" });
            }
            '.' if class == 0 => out.push_str("[^\\n\\r]"),
            _ => out.push(c),
        }
    }
    out.push_str(")$");
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn matches(xsd: &str, value: &str) -> bool {
        Regex::new(&translate(xsd)).unwrap_or_else(|e| panic!("{xsd}: {e}")).is_match(value)
    }

    #[test]
    fn xsd_patterns() {
        // the whole value must match
        assert!(matches("[a-z]+", "abc"));
        assert!(!matches("[a-z]+", "abc1"));
        // class subtraction
        assert!(matches("[a-z-[aeiou]]+", "bcd"));
        assert!(!matches("[a-z-[aeiou]]+", "bad"));
        // `^` and `$` as anchors, where modules mean them to be, and as characters elsewhere
        assert!(matches("^spiffe://.*", "spiffe://x"));
        assert!(matches("^a$|^b$", "b"));
        assert!(matches("a$b^c", "a$b^c"));
        assert!(matches("[^$^]+", "ab"));
        // escapes of XSD
        assert!(matches("\\i\\c*", "_a-1.b"));
        assert!(!matches("\\i\\c*", "1a"));
        assert!(matches("\\p{IsBasicLatin}+", "abc"));
        assert!(!matches("\\p{IsBasicLatin}+", "\u{e9}"));
        assert!(matches("\\P{IsBasicLatin}", "\u{e9}"));
        assert!(matches("\\w+", "ab1"));
        assert!(!matches("\\w+", "a_b")); // `_` is punctuation, which XSD's \w leaves out
        assert!(matches("[\\s\\d]+", "1 2"));
        assert!(!matches(".", "\r"));
        // characters `regex` would take for operators
        assert!(matches("[a&&b]+", "a&b"));
        // patterns of vendor models
        assert!(matches("[^\\]\\[]+", "abc"));
        assert!(matches("(.*\\S.*)|()", ""));
        assert!(matches("[A-Za-z0-9 !@#$%^&()|+=`~.,/_:;?\\-{}*\\\\\"\\[\\]]+", "a b~c&&d"));
        assert!(matches("([^./][^/]*)|(\\.[^\\./]+)|(\\.\\.[^/])+", ".hidden"));
    }
}
