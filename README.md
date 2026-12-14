# rustyang

A fast YANG parser and schema compiler in Rust.

```rust
let modules = rustyang::Modules::load_dir("yang", &[])?;
let schema = modules.compile(|module| module == "ietf-interfaces");

let enabled = schema.find("/interfaces/interface/enabled").unwrap();
assert!(enabled.validate("true").is_ok());
```