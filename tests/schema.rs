use rustyang::{BaseType, Modules, Node, NodeKind, Schema, ValueError};

fn compile(sources: &[(&str, &str)], root: &str) -> Schema {
    let modules = Modules::from_sources(sources);
    assert!(modules.diagnostics().is_empty(), "{:?}", modules.diagnostics());
    let schema = modules.compile(|module| module == root);
    assert!(schema.diagnostics().is_empty(), "{:?}", schema.diagnostics());
    schema
}

fn names<'a>(nodes: impl Iterator<Item = Node<'a>>) -> Vec<&'a str> {
    nodes.map(|n| n.name()).collect()
}

/// A `must` in an action's input is YANG 1.1 only, and braces and semicolons sit in strings and
/// comments.
const TOLERANT: &str = r#"module tolerant {
  yang-version 1.1;
  namespace "urn:tolerant";
  prefix t;
  list interface {
    key "name";
    leaf name { type string; }
    action simulate-removal {
      input {
        must "starts-with(../name, 'ethernet')" {
          error-message "a { brace } and a ; in a string";
        }
        // a comment with a } in it
        must 'true()';
        leaf enable { type boolean; }
      }
    }
    leaf description { type string; }
  }
}"#;

#[test]
fn a_statement_out_of_place_costs_nothing() {
    let schema = compile(&[("tolerant.yang", TOLERANT)], "tolerant");
    let interface = schema.root().child("interface").unwrap();
    assert_eq!(names(interface.keys()), ["name"]);
    assert_eq!(names(interface.children()), ["description", "name"]);
    // The action is no data, and its input is called that: a deviation's path says `/…/input/…`.
    let action = interface.schema_children().find(|n| n.kind() == NodeKind::Action).unwrap();
    assert_eq!((action.name(), names(action.schema_children())), ("simulate-removal", vec!["input", "output"]));
    assert_eq!(action.schema_children().next().unwrap().statement("must").count(), 2);
}

const STRINGS: &str = r#"module strs {
  namespace "urn:strs";
  prefix s;
  leaf a {
    type string;
    description
      "first line@
       second \"quoted\" line
         indented\ttab";
  }
  leaf b {
    type string;
    description 'single \n raw' + " and"
      + ' joined';
  }
  leaf c { type string; /* in between */ description "plain"; } // the end
}"#;

#[test]
fn strings_are_read_as_the_rfc_says() {
    // `@` stands for spaces at the end of a line, which an editor would drop from this file
    let source = STRINGS.replace('@', "   ");
    let schema = compile(&[("strs.yang", source.as_str())], "strs");
    let description = |leaf: &str| schema.root().child(leaf).unwrap().description();
    assert_eq!(description("a"), "first line\nsecond \"quoted\" line\n  indented\ttab");
    assert_eq!(description("b"), "single \\n raw and joined");
    assert_eq!(description("c"), "plain");
}

const STRUCTURE: &str = r#"module st {
  yang-version 1.1;
  namespace "urn:st";
  prefix st;

  grouping endpoint {
    leaf address { type string; description "addr"; }
    leaf port { type uint16 { range "1..1024"; } default 80; }
    container stats {
      config false;
      leaf packets { type uint64; }
    }
  }

  // this one needs the next one to have been applied
  augment "/st:system/st:server/st:transport/st:quic" {
    leaf zero-rtt { type boolean; }
  }
  augment "/st:system/st:server/st:transport" {
    case quic { leaf quic-version { type uint8; } }
  }

  container system {
    list server {
      key "name vrf";
      leaf name { type string; }
      leaf vrf { type string; }
      uses endpoint {
        refine port { default 443; description "refined"; }
        augment stats { leaf errors { type uint64; } }
      }
      choice transport {
        case tcp { leaf tcp-mss { type uint16; } }
        leaf udp { type empty; }
      }
      action restart {
        input { leaf force { type boolean; } }
      }
    }
  }
}"#;

#[test]
fn groupings_augments_choices_and_keys() {
    let schema = compile(&[("st.yang", STRUCTURE)], "st");
    let server = schema.root().child("system").unwrap().child("server").unwrap();
    assert_eq!(server.kind(), NodeKind::List);
    assert_eq!(names(server.keys()), ["name", "vrf"]);
    // sorted, with the choice and its cases looked through and the action left out
    assert_eq!(names(server.children()), ["address", "name", "port", "quic-version", "stats", "tcp-mss", "udp", "vrf", "zero-rtt"]);

    let port = server.child("port").unwrap();
    assert_eq!(port.default(), Some("443"));
    assert_eq!(port.description(), "refined");
    assert_eq!(port.ty().unwrap().range(), [(1i128, 1024i128)]);
    assert_eq!(port.validate("80"), Ok(()));
    assert_eq!(port.validate("0"), Err(ValueError::OutOfRange));
    assert_eq!(port.validate("http"), Err(ValueError::NotInteger));
    assert!(server.child("name").unwrap().is_key() && !port.is_key());

    // `config false` reaches what a grouping's augment adds
    let stats = server.child("stats").unwrap();
    assert!(server.is_config() && port.is_config() && !stats.is_config());
    assert!(!stats.child("packets").unwrap().is_config());
    assert!(!stats.child("errors").unwrap().is_config());

    // a leaf right in a choice gets a case of its own
    let udp = server.child("udp").unwrap();
    let case = udp.parent().unwrap();
    assert_eq!((case.kind(), case.name()), (NodeKind::Case, "udp"));
    assert_eq!(case.parent().unwrap().kind(), NodeKind::Choice);
    assert_eq!(udp.validate(""), Ok(()));
    assert_eq!(udp.validate("x"), Err(ValueError::HasValue));
    assert_eq!(server.child("zero-rtt").unwrap().path(), "/system/server/zero-rtt");

    let restart = server.schema_children().find(|n| n.name() == "restart").unwrap();
    assert_eq!(restart.kind(), NodeKind::Action);
    let input = restart.schema_children().next().unwrap();
    assert_eq!(input.kind(), NodeKind::Input);
    assert!(input.child("force").is_some());

    // A path leads back to its node, in an action too; only choices and cases have none of their own.
    assert_eq!(input.child("force").unwrap().path(), "/system/server/restart/input/force");
    assert_eq!(schema.find("/system/server[name='a'][vrf='b']/restart/output").map(|n| n.kind()), Some(NodeKind::Output));
    for node in schema.nodes().filter(|n| !matches!(n.kind(), NodeKind::Choice | NodeKind::Case)) {
        assert_eq!(schema.find(&node.path()).map(|n| n.id()), Some(node.id()), "{node:?}");
    }
}

const TYPES: &str = r#"module types {
  yang-version 1.1;
  namespace "urn:types";
  prefix t;

  typedef percent {
    type uint8 { range "0..100"; }
    units "%";
    default 50;
  }
  typedef small-percent { type percent { range "min..10"; } default 5; }
  typedef name {
    type string {
      length "1..8";
      pattern "[a-z]+";
      pattern "x.*" { modifier invert-match; }
    }
  }
  typedef either { type union { type percent; type name; } }
  identity proto;
  identity bgp { base proto; }
  identity ebgp { base bgp; }
}"#;

const APP: &str = r#"module app {
  yang-version 1.1;
  namespace "urn:app";
  prefix a;
  import types { prefix ty; }

  identity ospf { base ty:proto; }

  container c {
    leaf pct { type ty:percent; }
    leaf small { type ty:small-percent; }
    leaf name { type ty:name; }
    leaf proto { type identityref { base ty:proto; } }
    leaf mode { type enumeration { enum up; enum down; } }
    leaf ratio { type decimal64 { fraction-digits 2; range "0.5..10"; } }
    leaf flags { type bits { bit a; bit b; } }
    leaf any { type union { type ty:percent; type enumeration { enum auto; } } }
    leaf ref { type leafref { path "../pct"; } }
    leaf anchored { type string { pattern '^(a|b)$'; } }
    leaf-list tags { type string; }
    leaf blob { type binary { length "1..3"; } }
    leaf order { type enumeration { enum a { value 10; } enum b { value 5; } enum c; } }
    leaf marks { type bits { bit x { position 9; } bit y { position 2; } bit z; } }
    leaf nested { type union { type ty:either; type boolean; type union { type ty:percent; type ty:name; } } }
  }
}"#;

#[test]
fn types_and_values() {
    let schema = compile(&[("types.yang", TYPES), ("app.yang", APP)], "app");
    let c = schema.root().child("c").unwrap();
    let leaf = |name: &str| c.child(name).unwrap();
    let check = |name: &str, value: &str| leaf(name).validate(value);

    // a typedef from another module, with its units and default
    let pct = leaf("pct");
    let ty = pct.ty().unwrap();
    assert_eq!((ty.name(), ty.base()), ("percent", BaseType::Uint8));
    assert_eq!((pct.units(), pct.default()), ("%", Some("50")));
    assert_eq!(check("pct", "100"), Ok(()));
    assert_eq!(check("pct", "101"), Err(ValueError::OutOfRange));
    assert_eq!(check("pct", "-1"), Err(ValueError::OutOfRange));
    assert_eq!(check("pct", "1.5"), Err(ValueError::NotInteger));

    // a typedef that narrows another
    let small = leaf("small").ty().unwrap();
    assert_eq!(small.name(), "small-percent");
    assert_eq!(small.range(), [(0i128, 10i128)]);
    assert_eq!(check("small", "11"), Err(ValueError::OutOfRange));

    assert_eq!(leaf("name").ty().unwrap().patterns().collect::<Vec<_>>(), ["[a-z]+", "x.*"]);
    assert_eq!(check("name", "abc"), Ok(()));
    assert_eq!(check("name", ""), Err(ValueError::BadLength));
    assert_eq!(check("name", "abcdefghi"), Err(ValueError::BadLength));
    assert_eq!(check("name", "ABC"), Err(ValueError::PatternMismatch));
    assert_eq!(check("name", "xyz"), Err(ValueError::PatternMismatch)); // invert-match
    assert_eq!(check("anchored", "a"), Ok(()));
    assert_eq!(check("anchored", "c"), Err(ValueError::PatternMismatch));
    assert!(schema.unsupported_patterns().is_empty());

    // an identityref takes what is derived from its base, in any module, at any depth
    assert_eq!(leaf("proto").ty().unwrap().names().collect::<Vec<_>>(), ["bgp", "ebgp", "ospf"]);
    assert_eq!(check("proto", "ebgp"), Ok(()));
    assert_eq!(check("proto", "ty:bgp"), Ok(()));
    assert_eq!(check("proto", "proto"), Err(ValueError::UnknownIdentity));

    assert_eq!(leaf("mode").ty().unwrap().names().collect::<Vec<_>>(), ["up", "down"]);
    assert_eq!(check("mode", "up"), Ok(()));
    assert_eq!(check("mode", "sideways"), Err(ValueError::NotInEnum));

    assert_eq!(check("ratio", "0.5"), Ok(()));
    assert_eq!(check("ratio", "10"), Ok(()));
    assert_eq!(check("ratio", "10.01"), Err(ValueError::OutOfRange));
    assert_eq!(check("ratio", "1.234"), Err(ValueError::NotDecimal));
    assert_eq!(check("ratio", "abc"), Err(ValueError::NotDecimal));

    assert_eq!(check("flags", "a b"), Ok(()));
    assert_eq!(check("flags", "a c"), Err(ValueError::UnknownBit));

    assert_eq!(check("any", "50"), Ok(()));
    assert_eq!(check("any", "auto"), Ok(()));
    assert_eq!(check("any", "200"), Err(ValueError::NoUnionMember));

    // a leafref is checked against the leaf it points to, which only the node knows
    let reference = leaf("ref");
    assert_eq!(reference.ty().unwrap().leafref_path(), Some("../pct"));
    assert_eq!(reference.leafref_target().map(|n| n.name()), Some("pct"));
    assert_eq!(reference.validate("101"), Err(ValueError::OutOfRange));
    assert_eq!(reference.ty().unwrap().validate("101"), Ok(()));

    assert_eq!(leaf("tags").kind(), NodeKind::LeafList);

    // an enum or bit without a value gets one more than the highest before it
    assert_eq!(leaf("order").ty().unwrap().enums().collect::<Vec<_>>(), [("a", 10), ("b", 5), ("c", 11)]);
    assert_eq!(leaf("marks").ty().unwrap().enums().collect::<Vec<_>>(), [("x", 9), ("y", 2), ("z", 10)]);

    // a union in a union gives its types in its place, each once
    assert_eq!(leaf("nested").ty().unwrap().members().map(|t| t.name()).collect::<Vec<_>>(), ["percent", "name", "boolean"]);
    assert_eq!((check("nested", "100"), check("nested", "abc"), check("nested", "true")), (Ok(()), Ok(()), Ok(())));
    assert_eq!(check("nested", "ABC"), Err(ValueError::NoUnionMember));

    // a binary is base64, and as long as the octets it stands for
    assert_eq!(check("blob", "YWJj"), Ok(()));
    assert_eq!(check("blob", "YQ=="), Ok(()));
    assert_eq!(check("blob", "YW\n Jj"), Ok(()));
    assert_eq!(check("blob", "YWJjZA=="), Err(ValueError::BadLength));
    assert_eq!(check("blob", ""), Err(ValueError::BadLength));
    for text in ["abc", "YQ=", "YQ==YQ==", "YW*j", "===="] {
        assert_eq!(check("blob", text), Err(ValueError::NotBase64), "{text}");
    }
}

const MAIN: &str = r#"module main {
  namespace "urn:main";
  prefix m;
  include sub;
  container top { uses shared; }
}"#;

const SUB: &str = r#"submodule sub {
  belongs-to main { prefix m; }
  typedef local { type string { length "1..4"; } }
  grouping shared { leaf from-sub { type m:local; } }
}"#;

const EXT: &str = r#"module ext {
  namespace "urn:ext";
  prefix e;
  import main { prefix m; }
  augment "/m:top" { leaf added { type string; } }
}"#;

#[test]
fn submodules_and_augments_from_other_modules() {
    let sources = [("main.yang", MAIN), ("sub.yang", SUB), ("ext.yang", EXT)];
    let schema = compile(&sources, "main");
    let top = schema.root().child("top").unwrap();
    let from_sub = top.child("from-sub").unwrap();
    assert_eq!(from_sub.ty().unwrap().name(), "local");
    assert_eq!(from_sub.module(), "main");
    assert_eq!(from_sub.validate("12345"), Err(ValueError::BadLength));
    assert_eq!(top.child("added").unwrap().module(), "ext");

    // on its own, the augmenting module has nothing to add to
    assert_eq!(compile(&sources, "ext").root().children().count(), 0);
}

const BROKEN: &str = r#"module loops {
  namespace "urn:loops";
  prefix l;
  typedef a { type b; }
  typedef b { type a; }
  grouping g { container x { uses g; } }
  container c {
    uses g;
    leaf v { type a; }
    leaf w { type missing; }
    uses nowhere;
  }
  augment "/l:c/l:nothing" { leaf z { type string; } }
}"#;

#[test]
fn what_is_wrong_is_reported_and_the_rest_compiled() {
    let modules = Modules::from_sources(&[("loops.yang", BROKEN)]);
    let schema = modules.compile(|_| true);
    // Both typedefs of the cycle are reported.
    assert_eq!(schema.diagnostics().len(), 6, "{:?}", schema.diagnostics());
    assert_eq!(schema.diagnostics()[0].line, 6);
    let c = schema.root().child("c").unwrap();
    assert_eq!(names(c.children()), ["v", "w", "x"]);
    // a type that could not be made out takes anything
    assert_eq!(c.child("v").unwrap().validate("anything"), Ok(()));
    assert_eq!(c.child("w").unwrap().validate("anything"), Ok(()));
}

fn exercise(source: &str) {
    fn walk(n: Node) {
        for c in n.schema_children() {
            let _ = (c.path(), c.validate("1"), c.default(), c.keys().count(), c.children().count());
            let _ = (c.statements().count(), c.enabled(|_, _| false), c.source(), c.leafref_target(), c.child("nam"));
            let _ = c.ty().map(|t| t.enums().count());
            walk(c);
        }
    }
    // With a module that deviates from it, whatever it has come to be.
    let modules = Modules::from_sources(&[("m.yang", source), ("deviations.yang", DEVIATIONS), ("ext.yang", DEVICE_EXT)]);
    let schema = modules.compile(|_| true);
    walk(schema.root());
    let without = modules.compile_with_features(|_| true, |_, _| false);
    walk(without.root());
    let _ = (without.unsupported_patterns(), modules.features());
}

#[test]
fn nothing_panics() {
    for source in [STRUCTURE, TYPES, APP, BROKEN, STRINGS, SUB, DEVICE, NET] {
        // cut short anywhere
        for cut in 0..=source.len() {
            exercise(&source[..cut]);
        }
        // and with punctuation where it does not belong
        let mut bytes = source.as_bytes().to_vec();
        for i in 0..bytes.len() {
            let was = bytes[i];
            for c in *b"{}\"';/" {
                bytes[i] = c;
                exercise(std::str::from_utf8(&bytes).unwrap());
            }
            bytes[i] = was;
        }
    }
    // deeper than any stack
    let deep = format!("module d {{ namespace \"urn:d\"; prefix d; {}", "container a { ".repeat(20_000));
    let modules = Modules::from_sources(&[("d.yang", deep.as_str())]);
    assert_eq!(modules.diagnostics().len(), 1); // the blocks are never closed
    assert!(!modules.compile(|_| true).diagnostics().is_empty());
    let unions = format!("{}type string; {}", "type union { ".repeat(20_000), "} ".repeat(20_000));
    exercise(&format!("module t {{ namespace \"urn:t\"; prefix t; typedef a {{ {unions} }} leaf l {{ type a; }} }}"));
    // a long chain of unions, each of the one before twice: checked type by type, a value that
    // fits none would be tried more times than there is time for
    let mut chain = String::from("typedef t0 { type int8; } ");
    for i in 1..=2000 {
        chain.push_str(&format!("typedef t{i} {{ type union {{ type t{0}; type t{0} {{ length 1; }} }} }} leaf l{i} {{ type t{i}; default x; }} ", i - 1));
    }
    exercise(&format!("module u {{ namespace \"urn:u\"; prefix u; {chain} }}"));
}

#[test]
fn a_schema_is_shared_between_threads() {
    fn shared<T: Send + Sync>() {}
    shared::<Schema>();
    shared::<Modules>();
}

const DEVICE: &str = r#"module device {
  yang-version 1.1;
  namespace "urn:device";
  prefix dev;
  import ext { prefix e; }

  feature mpls;
  feature bgp;
  feature evpn;

  grouping timers {
    leaf hold { type uint16; default 90; must ". >= 3"; }
    leaf keepalive { type uint16; }
  }

  grouping restart {
    container graceful { if-feature evpn; leaf enabled { type boolean; } }
  }

  container system {
    presence "the system is set up";
    e:importance high;
    leaf name { type string; e:importance low; e:note; }
    leaf-list server { type string; min-elements 1; max-elements 4; ordered-by user; }
    leaf mode {
      type enumeration {
        enum off;
        enum on { value 5; }
        enum labelled { if-feature mpls; }
        enum auto;
      }
    }
    leaf flags { type bits { bit a; bit b { position 7; } bit c; } }
    list peer {
      key address;
      unique "name";
      leaf address { type string; }
      leaf name { type string; }
      uses timers {
        when "../name";
        if-feature "bgp and not evpn";
        refine hold { must ". <= 600"; }
        refine keepalive { if-feature mpls; }
      }
      // What a feature rules out is not missed by the refine that names it.
      uses restart { refine graceful/enabled { default true; } }
    }
    container mpls { if-feature dev:mpls; leaf enabled { type boolean; } }
    container either { if-feature "mpls or (bgp and evpn)"; }
    uses timers { if-feature evpn; }
    leaf legacy { type string; units "seconds"; default "x"; mandatory false; }
    leaf mtu { type uint16 { range "64..9000"; } }
  }
}"#;

const DEVICE_EXT: &str = r#"module ext {
  namespace "urn:ext";
  prefix x;
  import device { prefix d; }
  extension importance { argument level; }
  extension note;
  augment "/d:system" {
    when "d:name";
    if-feature "d:evpn";
    leaf evi { type uint32; }
  }
  augment "/d:system/d:peer" {
    leaf name { type string; }
  }
}"#;

const DEVIATIONS: &str = r#"module deviations {
  namespace "urn:deviations";
  prefix dv;
  import device { prefix d; }
  import ext { prefix x; }
  deviation "/d:system/d:legacy" { deviate not-supported; }
  deviation "/d:system/d:peer/x:name" { deviate not-supported; }
  deviation "/d:system/d:mtu" {
    deviate replace { type uint16 { range "1500..9000"; } }
    deviate add { default 1500; units bytes; }
  }
  deviation "/d:system/d:server" {
    deviate replace { max-elements 2; }
    deviate delete { min-elements 1; }
  }
  deviation "/d:system/d:peer/d:hold" {
    deviate delete { must ". >= 3"; default 90; }
    deviate add { must ". >= 30"; }
  }
  deviation "/d:system/d:nothing" { deviate not-supported; }
}"#;

fn statements<'a>(node: Node<'a>) -> Vec<(&'a str, &'a str)> {
    node.statements().collect()
}

#[test]
fn what_a_node_says_besides_its_type() {
    let schema = compile(&[("device.yang", DEVICE), ("ext.yang", DEVICE_EXT)], "device");
    let system = schema.find("/system").unwrap();
    assert_eq!(statements(system), [("presence", "the system is set up"), ("ext:importance", "high")]);
    assert_eq!(system.namespace(), "urn:device");
    let name = schema.find("/system/name").unwrap();
    assert_eq!(name.statement("ext:importance").next(), Some("low"));
    assert_eq!(name.statement("ext:note").next(), Some(""));
    assert_eq!(name.statement("ext:other").next(), None);
    let server = system.child("server").unwrap();
    assert_eq!((server.min_elements(), server.max_elements()), (1, Some(4)));
    assert_eq!((name.min_elements(), name.max_elements()), (0, None));
    assert_eq!(names(schema.nodes().filter(|n| n.kind() == NodeKind::Leaf && n.statement("must").next().is_some())), ["hold", "hold"]);

    // What a `uses` and an `augment` say is said of each node they bring, and a refine adds.
    let hold = schema.find("/system/peer[address='10.0.0.1/32']/hold").unwrap();
    assert_eq!(
        statements(hold),
        [("when", "../name"), ("if-feature", "device:bgp and not device:evpn"), ("must", ". >= 3"), ("must", ". <= 600")]
    );
    assert_eq!(statements(schema.find("/system/hold").unwrap()), [("if-feature", "device:evpn"), ("must", ". >= 3")]);
    let evi = schema.find("/system/evi").unwrap();
    assert_eq!((evi.module(), evi.namespace()), ("ext", "urn:ext"));
    assert_eq!(statements(evi), [("when", "d:name"), ("if-feature", "device:evpn")]);
    assert_eq!(schema.find("/system/mpls").unwrap().statement("if-feature").collect::<Vec<_>>(), ["device:mpls"]);
    assert_eq!(schema.find("/system/peer").unwrap().statement("unique").collect::<Vec<_>>(), ["name"]);

    // Enum values and bit positions: said, or one more than the one before.
    let mode = schema.find("/system/mode").unwrap().ty().unwrap();
    assert_eq!(mode.enums().collect::<Vec<_>>(), [("off", 0), ("on", 5), ("labelled", 6), ("auto", 7)]);
    let flags = system.child("flags").unwrap().ty().unwrap();
    assert_eq!(flags.enums().collect::<Vec<_>>(), [("a", 0), ("b", 7), ("c", 8)]);

    // Paths, and children of one name from two modules.
    assert!(schema.find("/").unwrap().parent().is_none());
    assert!(schema.find("/system/nothing").is_none() && schema.find("/system/name/more").is_none());
    assert_eq!(schema.find("device:system/ext:evi").unwrap().id(), evi.id());
    let peer = schema.find("/system/peer").unwrap();
    assert_eq!(peer.child("name").unwrap().module(), "device");
    assert_eq!(peer.child("ext:name").unwrap().module(), "ext");
    assert_eq!(names(peer.keys()), ["address"]);
    assert!(peer.child("other:name").is_none());

    // Where a node is defined, also one that a grouping brings.
    let (file, at) = hold.source().unwrap();
    assert_eq!((file, &DEVICE[at..at + 9], rustyang::line_col(DEVICE, at)), ("device.yang", "leaf hold", (12, 5)));
    assert_eq!(evi.source().map(|s| s.0), Some("ext.yang"));
    assert!(schema.root().source().is_none());
    assert_eq!(format!("{evi:?}"), "Leaf /system/evi");

}

#[test]
fn a_device_without_a_feature_has_no_node_for_it() {
    let modules = Modules::from_sources(&[("device.yang", DEVICE), ("ext.yang", DEVICE_EXT)]);
    let features: Vec<_> = modules.features().into_iter().map(|(m, f)| format!("{m}:{f}")).collect();
    assert_eq!(features, ["device:bgp", "device:evpn", "device:mpls"]);

    let with = |on: &[&str]| {
        let schema = modules.compile_with_features(|m| m == "device", |module, feature| module == "device" && on.contains(&feature));
        assert!(schema.diagnostics().is_empty(), "{:?}", schema.diagnostics());
        schema
    };
    let all = with(&["bgp", "evpn", "mpls"]);
    assert_eq!(names(all.find("/system").unwrap().children()), ["either", "evi", "flags", "hold", "keepalive", "legacy", "mode", "mpls", "mtu", "name", "peer", "server"]);
    assert_eq!(names(all.find("/system/peer").unwrap().children()), ["address", "graceful", "name", "name"]);
    assert_eq!(all.find("/system/peer/graceful/enabled").unwrap().default(), Some("true"));

    let none = with(&[]);
    assert_eq!(names(none.find("/system").unwrap().children()), ["flags", "legacy", "mode", "mtu", "name", "peer", "server"]);
    let mode = none.find("/system/mode").unwrap();
    assert_eq!(mode.ty().unwrap().enums().collect::<Vec<_>>(), [("off", 0), ("on", 5), ("auto", 7)]);
    assert_eq!(mode.validate("labelled"), Err(ValueError::NotInEnum));
    assert!(all.find("/system/mode").unwrap().validate("labelled").is_ok());

    // A refine's feature is one of the node it refines.
    let bgp = with(&["bgp"]);
    assert_eq!(names(bgp.find("/system/peer").unwrap().children()), ["address", "hold", "name", "name"]);
    assert_eq!(names(with(&["bgp", "mpls"]).find("/system/peer").unwrap().children()), ["address", "hold", "keepalive", "name", "name"]);
    assert_eq!(names(bgp.find("/system").unwrap().children()), ["flags", "legacy", "mode", "mtu", "name", "peer", "server"]);
    assert!(with(&["bgp", "evpn"]).find("/system/either").is_some());

    // The same question, asked of a schema that has everything.
    let schema = modules.compile(|m| m == "device");
    let hold = schema.find("/system/peer/hold").unwrap();
    assert!(hold.enabled(|_, feature| feature == "bgp"));
    assert!(!hold.enabled(|_, feature| feature == "bgp" || feature == "evpn"));
    assert!(schema.find("/system/name").unwrap().enabled(|_, _| false));
}

#[test]
fn deviations_make_the_schema_what_the_device_has() {
    let modules = Modules::from_sources(&[("device.yang", DEVICE), ("ext.yang", DEVICE_EXT), ("deviations.yang", DEVIATIONS)]);
    let schema = modules.compile(|m| m == "device");
    let messages: Vec<_> = schema.diagnostics().iter().map(|d| format!("{}:{}: {}", d.file, d.line, d.message)).collect();
    assert_eq!(messages, ["deviations.yang:20: no '/d:system/d:nothing' to deviate from"]);

    let system = schema.find("/system").unwrap();
    assert!(system.child("legacy").is_none());
    assert_eq!(names(schema.find("/system/peer").unwrap().children()), ["address", "graceful", "hold", "keepalive", "name"]);
    assert_eq!(schema.find("/system/peer/name").unwrap().module(), "device");
    assert_eq!(names(schema.find("/system/peer").unwrap().keys()), ["address"]);
    // No node is left that nothing leads to, and each still knows its parent.
    assert!(schema.nodes().all(|n| n.name() != "legacy"));
    assert!(schema.nodes().skip(1).all(|n| n.parent().is_some_and(|p| p.schema_children().any(|c| c.id() == n.id()))));
    assert_eq!(schema.find("/system/peer/keepalive").unwrap().path(), "/system/peer/keepalive");

    let mtu = system.child("mtu").unwrap();
    assert_eq!((mtu.default(), mtu.units()), (Some("1500"), "bytes"));
    assert_eq!(mtu.validate("1499"), Err(ValueError::OutOfRange));
    assert!(mtu.validate("1500").is_ok());
    let server = system.child("server").unwrap();
    assert_eq!((server.min_elements(), server.max_elements()), (0, Some(2)));
    let hold = schema.find("/system/peer/hold").unwrap();
    assert_eq!(hold.statement("must").collect::<Vec<_>>(), [". <= 600", ". >= 30"]);
    assert_eq!(hold.default(), None);
    assert_eq!(schema.find("/system/hold").unwrap().default(), Some("90"));
}

const NET: &str = r#"module net {
  namespace "urn:net";
  prefix n;
  list interface {
    key name;
    leaf name { type string { length "1..8"; } }
    choice kind { leaf alias { type leafref { path "../name"; } } }
  }
  container routing {
    leaf-list via { type leafref { path "/n:interface[n:name = current()]/n:name"; } }
    leaf source { type leafref { path "../../interface/name"; } }
    leaf hop { type leafref { path "../source"; } }
    leaf nowhere { type leafref { path "../missing"; } }
  }
}"#;

#[test]
fn leafrefs_point_to_their_leaf() {
    let modules = Modules::from_sources(&[("net.yang", NET)]);
    let schema = modules.compile(|_| true);
    let name = schema.find("/interface/name").unwrap();
    // `..` is a step in the data tree: the case and the choice around `alias` are passed over.
    for leaf in ["/routing/via", "/routing/source", "/interface/alias"] {
        let leaf = schema.find(leaf).unwrap();
        assert_eq!(leaf.leafref_target().map(|t| t.id()), Some(name.id()));
        assert_eq!(leaf.validate("123456789"), Err(ValueError::BadLength));
    }
    // A leafref to a leafref is checked against the leaf at the end.
    assert_eq!(schema.find("/routing/hop").unwrap().validate("123456789"), Err(ValueError::BadLength));
    assert!(schema.find("/routing/nowhere").unwrap().leafref_target().is_none());
    assert!(name.leafref_target().is_none());
    let messages: Vec<_> = schema.diagnostics().iter().map(|d| format!("{}: {}", d.line, d.message)).collect();
    assert_eq!(messages, ["13: the path '../missing' leads to no leaf"]);
}

const WIRES: &str = r#"module wires {
  yang-version 1.1;
  namespace "urn:wires";
  prefix w;
  import net { prefix n; }
  list interface {
    key name;
    leaf name { type uint8; }
  }
  leaf own { type leafref { path "/interface/name"; } }
  leaf theirs { type leafref { path "/n:interface/n:name"; } }
  leaf spaced { type leafref { path "/ w:interface [ w:name = current() ] / w:name"; } }
  rpc ping {
    input {
      leaf from { type leafref { path "/n:interface/n:name"; } }
      leaf to { type leafref { path "../from"; } }
    }
  }
  rpc reload;
  rpc status { output { leaf up { type boolean; } } }
  augment "/w:reload/w:input" { leaf force { type boolean; } }
}"#;

#[test]
fn a_path_says_which_module_each_step_is_of() {
    let modules = Modules::from_sources(&[("net.yang", NET), ("wires.yang", WIRES)]);
    let schema = modules.compile(|_| true);
    // Both modules have an `interface` at the top: a step is of the module its prefix says, and
    // of the leaf's own module without one.
    let (own, theirs) = (schema.find("/own").unwrap(), schema.find("/theirs").unwrap());
    assert_eq!(own.leafref_target().map(|t| (t.module(), t.path())), Some(("wires", "/interface/name".to_string())));
    assert_eq!(theirs.leafref_target().map(|t| t.module()), Some("net"));
    assert_eq!(own.validate("300"), Err(ValueError::OutOfRange));
    assert_eq!(theirs.validate("123456789"), Err(ValueError::BadLength));
    // A prefix means nothing outside its file, so the path has the module's name.
    assert_eq!(theirs.ty().unwrap().leafref_path(), Some("/net:interface/net:name"));
    assert_eq!(schema.find("/spaced").unwrap().ty().unwrap().leafref_path(), Some("/wires:interface[wires:name=current()]/wires:name"));
    assert_eq!(schema.find("/spaced").unwrap().leafref_target().map(|t| t.id()), own.leafref_target().map(|t| t.id()));

    // An operation has an input and an output, said or not, and its input is the top of a tree.
    let operation = |name: &str| schema.root().schema_children().find(|n| n.kind() == NodeKind::Rpc && n.name() == name).unwrap();
    let kinds = |n: Node| n.schema_children().map(|c| c.kind()).collect::<Vec<_>>();
    assert_eq!(kinds(operation("ping")), [NodeKind::Input, NodeKind::Output]);
    assert_eq!(kinds(operation("reload")), [NodeKind::Input, NodeKind::Output]);
    assert_eq!(kinds(operation("status")), [NodeKind::Input, NodeKind::Output]);
    let up = schema.find("/wires:status/output/up").unwrap();
    assert_eq!((up.path(), up.kind()), ("/status/output/up".to_string(), NodeKind::Leaf));
    let input = |name: &str| operation(name).schema_children().next().unwrap();
    assert_eq!(input("ping").child("to").unwrap().leafref_target().map(|t| t.name()), Some("from"));
    assert_eq!(names(input("reload").children()), ["force"]);
    assert_eq!(schema.diagnostics().len(), 1, "{:?}", schema.diagnostics()); // that of `net`

    // A path into a module that is not compiled leads nowhere, and that is not wrong.
    let alone = modules.compile(|module| module == "wires");
    assert!(alone.find("/theirs").unwrap().leafref_target().is_none());
    assert!(alone.find("/own").unwrap().leafref_target().is_some());
    assert!(alone.diagnostics().is_empty(), "{:?}", alone.diagnostics());
}

const LIB_OLD: &str = r#"module lib {
  namespace "urn:lib"; prefix l;
  revision 2020-01-01;
  typedef size { type uint8 { range "0..10"; } }
  identity kind;
  container top;
}"#;

const LIB_NEW: &str = r#"module lib {
  namespace "urn:lib"; prefix l;
  revision 2022-01-01;
  revision 2020-01-01;
  typedef size { type uint8 { range "0..100"; } }
  identity kind;
  container top { leaf here { type size; } }
}"#;

const PINNED: &str = r#"module pinned {
  yang-version 1.1;
  namespace "urn:pinned"; prefix p;
  import lib { prefix l; revision-date 2020-01-01; }
  import lib { prefix latest; }
  identity mine { base l:kind; }
  augment "/l:top" {
    leaf old { type l:size; }
    leaf new { type latest:size; }
    leaf kind { type identityref { base l:kind; } }
  }
}"#;

#[test]
fn an_import_gets_the_revision_it_asks_for() {
    let sources = [("lib@2020-01-01.yang", LIB_OLD), ("lib@2022-01-01.yang", LIB_NEW), ("pinned.yang", PINNED)];
    let schema = compile(&sources, "lib");
    // The typedefs are those of the revision; the nodes and identities those of the latest.
    assert_eq!(names(schema.root().children()), ["top"]);
    let range = |leaf: &str| schema.find(leaf).unwrap().ty().unwrap().range().to_vec();
    assert_eq!((range("/top/old"), range("/top/new"), range("/top/here")), (vec![(0, 10)], vec![(0, 100)], vec![(0, 100)]));
    assert_eq!(schema.find("/top/kind").unwrap().ty().unwrap().names().collect::<Vec<_>>(), ["mine"]);

    let lost = PINNED.replace("2020-01-01", "2019-01-01");
    let modules = Modules::from_sources(&[("lib.yang", LIB_NEW), ("pinned.yang", lost.as_str())]);
    let messages: Vec<_> = modules.diagnostics().iter().map(|d| format!("{}: {}", d.line, d.message)).collect();
    assert_eq!(messages, ["4: no revision 2019-01-01 of module lib: the latest is taken"]);
    assert_eq!(modules.compile(|m| m == "lib").find("/top/old").unwrap().ty().unwrap().range(), [(0, 100)]);
}

const FAULTY: &str = r#"module faulty {
  namespace "urn:faulty"; prefix f;
  typedef small { type uint8 { range "0..300"; } }
  typedef tiny { type string { length "1..4"; } }
  typedef wider { type tiny { length "1..8"; } }
  typedef colour { type enumeration { enum red; enum green; } }
  typedef more { type colour { enum red; enum blue; } }
  feature known;
  container c {
    leaf a { type small; }
    leaf a { type wider; }
    leaf untyped;
    leaf level { type uint8; default 300; }
    leaf hex { type uint8; default 0x1f; }
    leaf colour { type more; default green; }
    leaf kind { type identityref { base nothing; } }
    leaf gated { type string; if-feature known; }
    leaf lost { type leafref { path "../nowhere"; } }
    list keyless { leaf x { type string; } }
    list state { config false; leaf x { type string; } }
    list odd { key part; container part; }
  }
}"#;

#[test]
fn what_a_module_may_not_have_is_reported() {
    let modules = Modules::from_sources(&[("faulty.yang", FAULTY)]);
    assert!(modules.diagnostics().is_empty(), "{:?}", modules.diagnostics());
    let schema = modules.compile(|_| true);
    let mut messages: Vec<_> = schema.diagnostics().iter().map(|d| format!("{}: {}", d.line, d.message)).collect();
    messages.sort();
    assert_eq!(
        messages,
        [
            "11: 'a' is defined more than once",
            "12: a leaf has no type",
            "13: the default '300' is not of the type: out of range",
            "15: the default 'green' is not of the type: not one of the allowed values",
            "16: unknown identity 'nothing'",
            "18: the path '../nowhere' leads to no leaf",
            "19: a list of configuration has no key",
            "21: 'part' is a key and not a leaf",
            "3: '0..300' is not within what the type takes",
            "5: '1..8' is not within what the type takes",
            "7: 'blue' is not in the type that is narrowed",
        ]
    );
    // All of it is compiled all the same.
    assert_eq!(schema.find("/c").unwrap().children().count(), 12);

    let bare = Modules::from_sources(&[("bare.yang", "module bare { leaf x { type string; } }"), ("part.yang", "submodule part { belongs-to nothing { prefix n; } }")]);
    let messages: Vec<_> = bare.diagnostics().iter().map(|d| d.message.as_str()).collect();
    assert_eq!(messages, ["bare has no prefix", "bare has no namespace", "no such module: nothing"]);

    // One module and revision in two files: the first is used.
    let twice = Modules::from_sources(&[("a/lib.yang", LIB_OLD), ("b/lib.yang", LIB_OLD), ("lib.yang", LIB_NEW)]);
    let messages: Vec<_> = twice.diagnostics().iter().map(|d| format!("{}: {}", d.file, d.message)).collect();
    assert_eq!(messages, ["b/lib.yang: lib is already loaded from a/lib.yang: this file is not used"]);

    let types: String = (1..=300).map(|n| format!("type string {{ length {n}; }} ")).collect();
    let wide = format!("module wide {{ namespace \"urn:wide\"; prefix w; leaf l {{ type union {{ {types} }} }} }}");
    let schema = Modules::from_sources(&[("wide.yang", &wide)]).compile(|_| true);
    let messages: Vec<_> = schema.diagnostics().iter().map(|d| d.message.as_str()).collect();
    assert_eq!(messages, ["a union of more than 256 types"]);
    assert!(schema.find("/l").unwrap().validate("anything").is_ok());
}

#[test]
fn a_leaf_has_the_default_and_units_of_its_type() {
    let base = r#"module base {
      namespace "urn:base"; prefix b;
      typedef percent { type uint8 { range "0..100"; } units "%"; default 50; }
      grouping g { leaf share { type percent; } }
      leaf a { type percent; }
      leaf b { type percent; }
      leaf c { type percent; units points; default 60; }
      container needed { uses g { refine share { mandatory true; } } }
    }"#;
    let changes = r#"module changes {
      namespace "urn:changes"; prefix c;
      import base { prefix b; }
      deviation "/b:a" { deviate replace { type boolean; } }
      deviation "/b:c" { deviate delete { units points; default 60; } }
    }"#;
    let schema = compile(&[("base.yang", base), ("changes.yang", changes)], "base");
    let leaf = |path: &str| schema.find(path).unwrap();
    assert_eq!((leaf("/b").default(), leaf("/b").units()), (Some("50"), "%"));
    // The type a deviation puts in place has none to give; one that deletes the leaf's own leaves
    // those of the type.
    assert_eq!((leaf("/a").default(), leaf("/a").units()), (None, ""));
    assert_eq!((leaf("/c").default(), leaf("/c").units()), (Some("50"), "%"));
    // A leaf that must be set has no default.
    assert_eq!(leaf("/needed/share").default(), None);
}

#[test]
fn a_directory_is_loaded_as_its_files_are() {
    use std::fs;
    /// A directory that is removed when the test ends, passed or not.
    struct Removed(std::path::PathBuf);
    impl Drop for Removed {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    let removed = Removed(std::env::temp_dir().join(format!("rustyang-test-{}", std::process::id())));
    let dir = &removed.0;
    fs::create_dir_all(dir.join("sub/deeper")).unwrap();
    fs::create_dir_all(dir.join("skipped")).unwrap();
    // Large enough to be read and parsed in pieces, with many children that share eight bytes.
    let mut large = String::from("module large {\n  namespace \"urn:large\";\n  prefix l;\n");
    for c in 0..30 {
        large.push_str(&format!("  container c{c} {{\n"));
        for l in 0..1000 {
            large.push_str(&format!("    leaf interface-{l:07} {{\n      type string;\n      description\n        \"Leaf {l}\n         of {c}.\";\n    }}\n"));
        }
        if c == 1 {
            large.push_str("    leaf interface-0000500 {\n      type string;\n    }\n");
        }
        large.push_str("  }\n");
    }
    large.push_str("  container c0;\n}\n");
    assert!(large.len() > 2 << 20);
    let latin = b"module latin { namespace \"urn:latin\"; prefix la; leaf x { type string; description \"caf\xe9\"; } }";
    let texts = [("large.yang", large.as_str()), ("sub/main.yang", MAIN), ("sub/deeper/sub.yang", SUB), ("ext.yang", EXT)];
    for (name, text) in texts {
        fs::write(dir.join(name), text).unwrap();
    }
    fs::write(dir.join("latin.yang"), latin).unwrap();
    fs::write(dir.join("broken.yang"), "leaf x {").unwrap();
    fs::write(dir.join("notes.txt"), "module notes {").unwrap();
    fs::write(dir.join("skipped/main.yang"), MAIN.replace("top", "other")).unwrap();

    let loaded = Modules::load_dir(dir, &["skipped"]).unwrap();
    assert_eq!(loaded.files().len(), 5);
    let messages: Vec<_> = loaded.diagnostics().iter().map(|d| format!("{}: {}", d.file.rsplit('/').next().unwrap(), d.message)).collect();
    assert_eq!(messages, ["broken.yang: unexpected end of file: a '{' is never closed"]);
    let schema = loaded.compile(|_| true);
    assert_eq!(names(schema.root().children()).len(), 33);
    assert_eq!(schema.find("/x").unwrap().description(), "caf\u{fffd}");
    let leaf = schema.find("/c29/interface-0000999").unwrap();
    assert_eq!(leaf.description(), "Leaf 999\nof 29.");
    let (file, at) = leaf.source().unwrap();
    assert!(file.ends_with("large.yang") && large[at..].starts_with("leaf interface-0000999"));
    let messages: Vec<_> = schema.diagnostics().iter().map(|d| d.message.as_str()).collect();
    assert_eq!(messages, ["'c0' is defined more than once", "'interface-0000500' is defined more than once"]);
    // Three lines of header, `c0` with its thousand leaves of six lines each, and those of `c1`.
    assert_eq!(schema.diagnostics()[1].line, 3 + 6002 + 1 + 6000 + 1);

    // The same as from the texts, node for node.
    let sources = Modules::from_sources(&texts).compile(|_| true);
    fn said(schema: &Schema) -> Vec<(String, NodeKind, String, Option<usize>)> {
        let nodes = schema.nodes().filter(|n| n.module() != "latin");
        nodes.map(|n| (n.path(), n.kind(), n.description().to_string(), n.source().map(|s| s.1))).collect()
    }
    assert!(said(&schema) == said(&sources));
    for node in schema.find("/c7").unwrap().children() {
        assert_eq!(node.parent().unwrap().child(node.name()).map(|n| n.id()), Some(node.id()));
    }

    assert!(Modules::load_dir(dir.join("nowhere"), &[]).is_err());
}
