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
