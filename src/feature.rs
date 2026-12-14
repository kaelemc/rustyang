//! `if-feature` expressions (RFC 7950, 7.20.2): feature names joined by `not`, `and`, `or` and
//! parentheses.

/// Nesting limit for `not` and parentheses: the parser is recursive.
const MAX_DEPTH: u32 = 32;

/// The names, operators and parentheses of an expression.
pub(crate) fn tokens(expr: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut start = None;
    for (i, c) in expr.char_indices() {
        if c.is_whitespace() || c == '(' || c == ')' {
            if let Some(from) = start.take() {
                out.push(&expr[from..i]);
            }
            if !c.is_whitespace() {
                out.push(&expr[i..i + 1]);
            }
        } else if start.is_none() {
            start = Some(i);
        }
    }
    out.extend(start.map(|from| &expr[from..]));
    out
}

/// Evaluates an expression over `module:feature` names, with `enabled` saying which are on. A
/// malformed expression is false.
pub(crate) fn holds(expr: &str, enabled: &dyn Fn(&str, &str) -> bool) -> bool {
    let tokens = tokens(expr);
    let mut at = 0;
    either(&tokens, &mut at, enabled, 0) && at == tokens.len()
}

fn either(tokens: &[&str], at: &mut usize, enabled: &dyn Fn(&str, &str) -> bool, depth: u32) -> bool {
    let mut value = both(tokens, at, enabled, depth);
    while tokens.get(*at) == Some(&"or") {
        *at += 1;
        let right = both(tokens, at, enabled, depth);
        value = value || right;
    }
    value
}

fn both(tokens: &[&str], at: &mut usize, enabled: &dyn Fn(&str, &str) -> bool, depth: u32) -> bool {
    let mut value = one(tokens, at, enabled, depth);
    while tokens.get(*at) == Some(&"and") {
        *at += 1;
        let right = one(tokens, at, enabled, depth);
        value = value && right;
    }
    value
}

fn one(tokens: &[&str], at: &mut usize, enabled: &dyn Fn(&str, &str) -> bool, depth: u32) -> bool {
    let token = tokens.get(*at).copied().unwrap_or(")");
    if depth >= MAX_DEPTH || matches!(token, ")" | "and" | "or") {
        *at = usize::MAX; // malformed: stop reading, so `holds` is false
        return false;
    }
    *at += 1;
    match token {
        "not" => !one(tokens, at, enabled, depth + 1),
        "(" => {
            let value = either(tokens, at, enabled, depth + 1);
            if tokens.get(*at) != Some(&")") {
                *at = usize::MAX;
                return false;
            }
            *at += 1;
            value
        }
        name => {
            let (module, feature) = name.split_once(':').unwrap_or(("", name));
            enabled(module, feature)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn expressions() {
        let on = |module: &str, feature: &str| module == "m" && matches!(feature, "a" | "b");
        for (expr, value) in [
            ("m:a", true),
            ("m:c", false),
            ("x:a", false),
            ("not m:c", true),
            ("m:a and m:b", true),
            ("m:a and m:c", false),
            ("m:c or m:a and m:b", true),
            ("(m:c or m:a) and not m:b", false),
            ("not (m:c or (m:a and m:c))", true),
            ("m:c or not(m:c)", true),
            // malformed
            ("", false),
            ("m:a m:b", false),
            ("m:a and", false),
            ("(m:a", false),
            ("m:a)", false),
            ("not", false),
        ] {
            assert_eq!(holds(expr, &on), value, "{expr}");
        }
        let deep = format!("{}m:a{}", "(".repeat(100_000), ")".repeat(100_000));
        assert!(!holds(&deep, &on));
        assert!(!holds(&"not ".repeat(100_000), &on));
    }
}
