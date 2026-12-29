//! A name in a `with` or an `#[allow_effects(..)]` means the same whatever file it is written in.

use std::path::Path;
use std::process::Command;

/// What `rsfx check` says of a program of these files (the first is its entry).
fn checked(name: &str, files: &[(&str, &str)]) -> Vec<String> {
    said_by("check", name, files)
}

fn said_by(command: &str, name: &str, files: &[(&str, &str)]) -> Vec<String> {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("effect_names")
        .join(name);
    std::fs::create_dir_all(&dir).unwrap();
    for (file, text) in files {
        std::fs::write(dir.join(file), text).unwrap();
    }
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(&dir)
        .args(["--work-dir", "work", command, files[0].0])
        .output()
        .unwrap();
    let text = String::from_utf8([out.stdout, out.stderr].concat()).unwrap();
    text.lines().map(str::to_string).collect()
}

#[test]
fn an_alias_of_another_file_is_found_in_every_place() {
    let main = r#"mod ports;
#[allow_effects(P)]
mod work {
    pub fn bare() with P { println!("bare"); }
    pub fn braced() with { P } { println!("braced"); }
}
fn main() {}
"#;
    let files = [
        ("main.rsfx", main),
        ("ports.rsfx", "pub type P = { Console };\n"),
    ];
    assert_eq!(checked("places", &files), ["OK"]);
}

#[test]
fn the_alias_of_the_root_comes_before_one_of_a_child_in_another_file() {
    let main = "mod low;\ntype P = { Console };\nfn main() {}\n";
    let low = "mod deep { pub type P = { FS }; }\npub fn f() with P { println!(\"x\"); }\n";
    let files = [("main.rsfx", main), ("low.rsfx", low)];
    assert_eq!(checked("root-first", &files), ["OK"]);
}

#[test]
fn what_is_wrong_in_an_alias_of_another_file_is_said_in_that_file() {
    let main = "mod ports;\nfn f() with P {}\nfn main() {}\n";
    let ports = "pub type P = { Clokc };\n";
    let said = checked("wrong", &[("main.rsfx", main), ("ports.rsfx", ports)]);
    assert_eq!(said.len(), 1, "{said:#?}");
    assert!(
        said[0].contains("[E0103] ports.rsfx:1: effect alias `P` names `Clokc`"),
        "{said:#?}"
    );
}

#[test]
fn a_module_that_cannot_be_read_is_all_that_is_said() {
    let main = "mod gone;\nfn f() with { Clokc } { println!(\"x\"); }\nfn main() {}\n";
    let said = checked("unread", &[("main.rsfx", main)]);
    assert!(said.len() == 1 && said[0].contains("E0583"), "{said:#?}");
}

/// `rsfx test` leaves out test code that holds nothing to try, and what is wrong in it with it.
#[test]
fn a_name_that_only_left_out_test_code_has_is_said_by_rsfx_test() {
    let rest = "#[property]\nfn p(n: u64) -> bool { n == n }\nfn main() {}\n";
    for (name, main) in [
        (
            "test-unread",
            "#[cfg(test)]\nmod gone;\nfn f() with { Clokc } { println!(\"x\"); }\n",
        ),
        (
            "test-alias",
            "#[cfg(test)]\nmod t { pub type P = { Clokc }; }\nfn f() with P { println!(\"x\"); }\n",
        ),
    ] {
        let said = said_by("test", name, &[("main.rsfx", &format!("{main}{rest}"))]);
        assert!(
            said.len() == 1 && said[0].contains("[E0103] main.rsfx:3: function `f` names "),
            "{name}: {said:#?}"
        );
    }
}

/// What `E0114` says of a second declaration in a module of another path.
fn too(at: &str, name: &str, module: &str, first: &str) -> String {
    format!(
        "error[E0114] {at}: effect `{name}` is declared in {module}, too ({first}): rsfx knows an effect by its name alone, so give one of them another"
    )
}

/// What `E0114` says of `Fs` and `FS`.
fn built_in(at: &str, name: &str, first_name: &str, module: &str, first: &str) -> String {
    format!(
        "error[E0114] {at}: effect `{name}` is the same built-in effect as `{first_name}`, which is declared in {module} ({first}): keep one of them"
    )
}

#[test]
fn a_second_effect_of_a_name_is_an_error_in_either_order() {
    let a =
        "mod a { #[effect] pub trait Tx { #[transition(Open -> Closed)] fn commit(&self); } }\n";
    let b = "mod b { #[effect] pub trait Tx { fn commit(&self); } }\n";
    let rest = "mod c {\n    use crate::a::Tx;\n    pub fn end() with { Tx(Open -> Closed) } { Tx::commit(); }\n}\nfn main() {}\n";
    for (name, main, module) in [
        ("twice-behind", format!("{a}{b}{rest}"), "`a`"),
        ("twice-in-front", format!("{b}{a}{rest}"), "`b`"),
    ] {
        assert_eq!(
            checked(name, &[("main.rsfx", &main)]),
            [too("main.rsfx:2", "Tx", module, "main.rsfx:1")],
            "{name}"
        );
    }
}

#[test]
fn what_two_effects_of_a_name_would_mix_up_is_not_said() {
    let store = |mod_name: &str, receiver: &str| {
        format!("mod {mod_name} {{ #[effect] pub trait Store {{ fn put({receiver}); }} }}\n")
    };
    let changed = format!(
        "{}{}mod c {{\n    use crate::a::Store;\n    pub fn save() with {{ Store }} {{ Store::put(); }}\n}}\nfn main() {{}}\n",
        store("a", "&mut self"),
        store("b", "&self"),
    );
    let handed_on = format!(
        "{}{}mod low {{ use crate::b::Store; pub fn save() with {{ Store }} {{ Store::put(); }} }}\nmod high {{ use crate::a::Store; pub fn run() with {{ Store }} {{ crate::low::save(); }} }}\nfn main() {{}}\n",
        store("a", "&self"),
        store("b", "&self"),
    );
    for (name, main) in [("twice-mut", changed), ("twice-handed-on", handed_on)] {
        assert_eq!(
            checked(name, &[("main.rsfx", &main)]),
            [too("main.rsfx:2", "Store", "`a`", "main.rsfx:1")],
            "{name}"
        );
    }
}

#[test]
fn every_later_declaration_of_an_effect_is_said_with_the_first() {
    let tx = "#[effect] pub trait Tx { fn go(&self); }";

    let main = "mod a { #[effect] pub trait App { fn put(&self); } }\nmod b { #[effect] pub struct App<'a> { pub held: &'a u64 } }\nfn main() {}\n";
    assert_eq!(
        checked("twice-struct", &[("main.rsfx", main)]),
        [too("main.rsfx:2", "App", "`a`", "main.rsfx:1")]
    );

    let main = "mod a { #[effect] pub trait Fs { fn read(&self); } }\nmod b { #[effect] pub trait FS { fn read(&self); } }\nfn main() {}\n";
    assert_eq!(
        checked("twice-fs", &[("main.rsfx", main)]),
        [built_in("main.rsfx:2", "FS", "Fs", "`a`", "main.rsfx:1")]
    );

    let main = format!("mod a {{ {tx} }}\nmod b {{ {tx} }}\nmod c {{ {tx} }}\nfn main() {{}}\n");
    assert_eq!(
        checked("twice-three", &[("main.rsfx", &main)]),
        [
            too("main.rsfx:2", "Tx", "`a`", "main.rsfx:1"),
            too("main.rsfx:3", "Tx", "`a`", "main.rsfx:1"),
        ]
    );

    let files = [
        ("main.rsfx", "mod a;\nmod b;\nfn main() {}\n"),
        ("a.rsfx", tx),
        ("b.rsfx", tx),
    ];
    assert_eq!(
        checked("twice-files", &files),
        [too("b.rsfx:1", "Tx", "`a`", "a.rsfx:1")]
    );

    let main = format!("{tx}\nmod a {{ {tx} }}\nfn main() {{}}\n");
    assert_eq!(
        checked("twice-root", &[("main.rsfx", &main)]),
        [too(
            "main.rsfx:2",
            "Tx",
            "the root of the program",
            "main.rsfx:1"
        )]
    );
}

#[test]
fn a_built_in_effect_declared_with_both_its_names_is_an_error() {
    for (name, first, later) in [("both-fs-first", "Fs", "FS"), ("both-fs-last", "FS", "Fs")] {
        let main = format!(
            "#[effect] trait {first} {{ fn read(&self); }}\n#[effect] trait {later} {{ fn read(&self); }}\nfn main() {{}}\n"
        );
        assert_eq!(
            checked(name, &[("main.rsfx", &main)]),
            [built_in(
                "main.rsfx:2",
                later,
                first,
                "the root of the program",
                "main.rsfx:1"
            )],
            "{name}"
        );
    }
}

#[test]
fn an_effect_a_cfg_chooses_is_one_where_both_say_the_same() {
    let ports = "#[effect]\npub trait Log { fn put(&self); }\n#[effect]\npub trait Tick { fn tick(&self); }\n";
    let split = |name: &str, unix: &str, other: &str| {
        let main = format!(
            "#[cfg(unix)]\nmod imp {{ {unix} }}\n#[cfg(not(unix))]\nmod imp {{ {other} }}\n{ports}fn main() {{}}\n"
        );
        checked(name, &[("main.rsfx", &main)])
    };
    let differ = |name: &str| {
        format!(
            "error[E0114] main.rsfx:4: effect `{name}` is declared in `imp` more than once, and not the same each time (main.rsfx:2): write both the same"
        )
    };

    let tx = |transition: &str, gives: u64| {
        format!("#[effect] pub trait Tx {{ {transition}fn go(&self) -> u64 {{ {gives} }} }}")
    };
    assert_eq!(split("cfg-body", &tx("", 1), &tx("", 2)), ["OK"]);
    let step = "#[transition(Open -> Closed)] ";
    assert_eq!(
        split("cfg-transition", &tx("", 1), &tx(step, 1)),
        [differ("Tx")]
    );

    let app = "#[effect] pub struct App<'a> { pub log: &'a dyn crate::Log }";
    let more = "#[effect] pub struct App<'a> { pub log: &'a dyn crate::Log, pub tick: &'a dyn crate::Tick }";
    assert_eq!(split("cfg-struct", app, app), ["OK"]);
    assert_eq!(split("cfg-field", app, more), [differ("App")]);
}

#[test]
fn a_second_effect_on_the_line_of_a_body_keeps_rustc_and_verus_out() {
    let main = "mod a { #[effect] pub trait Tx { fn go(&self) -> u64 { 1 } } }\nmod b { #[effect] pub trait Tx { fn go(&self) -> u64 { 1 } } }\nfn same(n: u64) -> u64 ensures result == n { n }\nfn main() { let _n: u64 = \"no number\"; }\n";
    let error = too("main.rsfx:2", "Tx", "`a`", "main.rsfx:1");
    assert_eq!(
        checked("twice-body", &[("main.rsfx", main)]),
        [error.as_str()]
    );
    let said = said_by("verify", "twice-proved", &[("main.rsfx", main)]);
    assert_eq!(said.first(), Some(&error), "{said:#?}");
    assert!(
        !said.iter().any(|line| line.starts_with("VERIFIED")),
        "{said:#?}"
    );
}

#[test]
fn an_effect_may_have_the_name_of_an_alias_or_of_a_plain_trait() {
    let main = "mod a { #[effect] pub trait Store { fn put(&self); } }\nmod b { pub type Store = { Console }; }\nmod c { pub trait Store {} }\nfn main() {}\n";
    assert_eq!(checked("not-twice", &[("main.rsfx", main)]), ["OK"]);
}
