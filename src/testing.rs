//! Shared by the unit tests: modules to compile, and a way to compare schemas.

use std::fmt::Write;

use crate::{Node, Schema, Type};

/// Modules that between them use every kind of statement the compiler handles.
pub(crate) const MODULES: &[(&str, &str)] = &[
    (
        "base.yang",
        r#"module base {
  namespace "urn:base"; prefix b;
  include base-sub;
  feature fast;
  identity animal;
  identity bird { base animal; }
  identity owl { base bird; if-feature fast; }
  extension note { argument text; }
  typedef percent { type uint8 { range "0..100"; } units "%"; default 50; }
  typedef name { type string { length "1..8"; pattern '[a-z]+'; pattern 'x.*' { modifier invert-match; } } }
  grouping endpoint {
    leaf host { type name; mandatory true; description "The
      host."; }
    leaf port { type uint16 { range "1..1024 | 8080"; } default 80; b:note "a port"; }
    container tls { presence "on"; leaf level { type percent; } }
  }
  typedef either { type union { type percent; type name; } }
  grouping pair { container first { uses endpoint; } container second { uses endpoint { refine port { default 81; } refine tls { if-feature fast; } } } }
  container system {
    description "All of it.";
    leaf id { type union { type uint32; type enumeration { enum auto; enum none { value 7; } enum low { value 2; } enum next; } } }
    leaf any { type union { type either; type boolean; type percent; } }
    leaf kind { type identityref { base animal; } }
    leaf flags { type bits { bit a; bit b { position 5; } } }
    leaf ratio { type decimal64 { fraction-digits 2; range "0.5..2"; } }
    leaf-list tags { type string; ordered-by user; max-elements 4; }
    list server {
      key "name port";
      unique "host";
      leaf name { type name; }
      uses endpoint { refine host { mandatory false; } augment tls { leaf cipher { type string; if-feature fast; } } }
      list path { key id; leaf id { type uint8; } leaf to { type leafref { path "../../name"; } } min-elements 1; }
      action restart { input { leaf force { type boolean; } } output { leaf done { type empty; } } }
    }
    choice transport {
      case tcp { leaf window { type uint32; } }
      container udp { leaf checksum { type boolean; } }
      leaf none { type empty; }
    }
    container state { config false; leaf up { type boolean; } uses pair; }
    anydata blob;
    anyxml legacy { status obsolete; }
  }
  rpc reset { input { leaf delay { type percent; } } }
  rpc poll { output { leaf up { type boolean; } } }
  notification changed { leaf what { type string; } }
  leaf broken { type nothing; }
  uses nowhere;
}"#,
    ),
    ("base-sub.yang", r#"submodule base-sub { belongs-to base { prefix b; } container extra { leaf more { type b:percent; when "../more"; must ". > 1"; } } }"#),
    (
        "more.yang",
        r#"module more {
  namespace "urn:more"; prefix m;
  import base { prefix b; }
  identity fish { base b:animal; }
  augment "/b:system/m:added/m:inner" { leaf deepest { type b:name; } }
  augment "/b:system" { when "b:id"; container added { container inner { leaf deep { type string; } } uses b:pair; } leaf late { type leafref { path "/b:system/b:server/b:name"; } } }
  augment "/b:system/m:added/m:first" { leaf extra { type string; } }
  augment "/b:system/b:transport" { leaf quic { type boolean; } case sctp { leaf streams { type uint8; } } }
  augment "/b:system/b:server" { if-feature b:fast; leaf weight { type b:percent; status deprecated; } }
  augment "/b:system/b:nothing" { leaf lost { type string; } }
  deviation "/b:system/b:blob" { deviate not-supported; }
  deviation "/b:system/b:ratio" { deviate replace { type string; default "1"; } }
  deviation "/b:system/b:tags" { deviate add { max-elements 2; must "true()"; } }
}"#,
    ),
];

fn ty(out: &mut String, t: Type, depth: u32) {
    let _ = write!(out, "{}:{:?} names={:?} enums={:?} range={:?} length={:?}", t.name(), t.base(), t.names().collect::<Vec<_>>(), t.enums().collect::<Vec<_>>(), t.range(), t.length());
    let _ = write!(out, " patterns={:?} digits={} path={:?} default={:?} [", t.patterns().collect::<Vec<_>>(), t.fraction_digits(), t.leafref_path(), t.default());
    for member in t.members().filter(|_| depth < 8) {
        ty(out, member, depth + 1);
        out.push(';');
    }
    out.push(']');
}

/// Everything the public API says about every node, to compare two schemas. Values are validated
/// against every leaf on the way, so that an unsound schema shows.
pub(crate) fn describe(schema: &Schema) -> String {
    let mut out = String::new();
    for d in schema.diagnostics() {
        let _ = writeln!(out, "{d}");
    }
    for n in schema.nodes() {
        let ids = |nodes: &mut dyn Iterator<Item = Node>| nodes.map(|n| n.id()).collect::<Vec<_>>();
        let flags = [n.is_config(), n.is_mandatory(), n.is_presence(), n.is_key(), n.is_user_ordered(), n.is_deprecated(), n.is_obsolete()];
        let _ = write!(out, "{} {n:?} name={} parent={:?} module={} namespace={} flags={flags:?}", n.id(), n.name(), n.parent().map(|p| p.id()), n.module(), n.namespace());
        let _ = write!(out, " elements={}..{:?} units={} defaults={:?}", n.min_elements(), n.max_elements(), n.units(), n.defaults().collect::<Vec<_>>());
        let _ = write!(out, " keys={:?} data={:?} schema={:?} leafref={:?}", ids(&mut n.keys()), ids(&mut n.children()), ids(&mut n.schema_children()), n.leafref_target().map(|t| t.id()));
        let _ = write!(out, " source={:?} statements={:?} description={:?}", n.source(), n.statements().collect::<Vec<_>>(), n.description());
        let found = n.children().all(|c| n.child(c.name()).is_some());
        let _ = write!(out, " found={found} values={:?} type=", ["", "1", "abc", "true", "1.50"].map(|value| n.validate(value).is_ok()));
        if let Some(t) = n.ty() {
            ty(&mut out, t, 0);
        }
        out.push('\n');
    }
    let _ = writeln!(out, "{:?}", schema.unsupported_patterns());
    out
}
