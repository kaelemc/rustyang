# rustyang

A fast YANG (RFC 7950) parser and schema compiler for Rust. It is a library only: no CLI, no
protocol or editor code. This file is the documentation, for using the crate and for changing it.

## Using it

```rust
let modules = rustyang::Modules::load_dir("yang", &[])?;
let schema = modules.compile(|module| module == "ietf-interfaces");

let interface = schema.find("/interfaces/interface").unwrap();
for node in interface.children() {
    println!("{} {:?}", node.name(), node.ty().map(|t| t.base()));
}
assert!(interface.child("enabled").unwrap().validate("true").is_ok());
```

- `Modules`: `load_dir(dir, skip_dirs)` or `from_sources(&[(name, text)])`, then `compile(roots)` or
  `compile_with_features(roots, enabled)`. Also `features()`, `diagnostics()`, `files()`.
- `Schema`: `root()`, `find(path)`, `node(id)`, `nodes()`, `len()`, `diagnostics()`,
  `unsupported_patterns()`, and `write` / `read` to cache a compiled schema as bytes.
- `Node`: `name`, `kind`, `module`, `namespace`, `description`, `units`, `path`, `parent`,
  `child(name)`, `children`, `schema_children`, `keys`, `ty`, `default(s)`, `leafref_target`,
  `source`, `statements`, `statement(keyword)`, `min_elements`, `max_elements`, `enabled`,
  `validate(value)`, and `is_config`, `is_mandatory`, `is_presence`, `is_key`, `is_user_ordered`,
  `is_deprecated`, `is_obsolete`.
- `Type`: `name`, `base`, `names`, `enums`, `members`, `range`, `length`, `patterns`,
  `fraction_digits`, `leafref_path`, `default`, `validate(value)`.
- `rustyang::parse`: the statements of a file as written, without compiling.

Full signatures and details: `cargo doc --open`.

## Behaviour to know

- A `Schema` is immutable, `Send` and `Sync`, and independent of the `Modules` it came from.
  `compile` reads no files and can be called again for other roots.
- Nothing in a module is fatal. What cannot be compiled, or breaks the RFC, is reported in
  `Modules::diagnostics` or `Schema::diagnostics`, and the rest is compiled anyway.
- Of two files with one module and revision, the first is used and the other is reported.
- More than 16,777,216 nodes are not compiled: the schema is then the root alone, with a
  diagnostic. A few groupings that each use another twice would otherwise fill the memory.
- `children` and `child` give data nodes and look through choices and cases; `schema_children`
  gives everything as defined.
- `find` takes the path that `path` gives. An RPC, action or notification is a step of it, and so
  is its `input` or `output` (`/reset/input/delay`); choices and cases are not.
- When two modules define a child of the same name, `child("module-name:name")` picks one.
- Every RPC and action has an `input` and an `output` node, in that order, written or not.
- The types of a union are flat: a union in a union gives its types in its place, each once.
- A leafref path is stored with module names in place of prefixes. `Node::validate` follows a
  leafref to the leaf it points to; `Type::validate` cannot.
- An import with a `revision-date` takes typedefs and groupings from that revision; nodes,
  identities and features always come from the latest.
- A pattern the `regex` crate cannot run accepts any value. The prefix of an identity in a value
  is ignored.
- `must`, `when`, `unique`, `min-elements`, `max-elements` and extensions are kept as written and
  not evaluated or enforced. Instance data (JSON, XML) is not read. YIN is not supported.

## Changing it

```sh
cargo test
cargo clippy --all-targets
cargo doc --no-deps
```

- `src/parse.rs`: text to statements. Knows no grammar.
- `src/modules.rs`: loads files; links imports, includes and revisions.
- `src/compile.rs`: statements to a `Schema`, in parallel for large inputs.
- `src/schema.rs`, `src/types.rs`, `src/pattern.rs`, `src/feature.rs`: the schema and its queries.
- `src/cache.rs`: a schema to bytes and back.
- `tests/schema.rs`: behaviour tests through the public API.

Rules:

- Performance is a goal. Measure before and after any change to parsing, compiling or lookup, and
  do not trade measured speed for simpler code.
- No input may cause a panic.
- No `unsafe` (the crate forbids it). Dependencies stay `regex` and `memchr`.
- A parallel compile gives the same schema as one thread. `compile::tests` checks this; keep it true.
- Bump `VERSION` in `src/cache.rs` when the written format or the meaning of stored data changes.
- Comments are short and plain: what the code is and why. No history, no narration.
- Keep the repo lean: no examples, extra documents or convenience aliases unless asked for.
