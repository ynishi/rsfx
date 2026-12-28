//! `#[linear]` structs through `rsfx check` and `rsfx run`: rsfx says what is lost, and rustc what
//! is used twice.

use std::path::Path;
use std::process::Command;

/// What `rsfx <command>` says of a program.
fn said_by(command: &str, name: &str, program: &str) -> String {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("linear")
        .join(name);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("main.rsfx"), program).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(&dir)
        .args(["--work-dir", "work", command, "main.rsfx"])
        .output()
        .unwrap();
    String::from_utf8([out.stdout, out.stderr].concat()).unwrap()
}

/// `struct P;`, which is taken apart by its name alone, and `struct B {}`, which is not.
const UNIT: &str = "#[linear]\npub struct P;\n#[linear]\npub struct B {}\nmod m { #[linear] pub struct Q; }\nuse m::Q as R;\n";

#[test]
fn the_name_of_a_unit_struct_takes_it_apart() {
    for (at, code) in [
        "fn f(x: P) { let P = x; }",
        "fn f(x: P) { match x { P => {} } }",
        "fn f(x: Option<P>) { if let Some(P) = x {} }",
        "fn f(x: (P, u64)) -> u64 { let (P, n) = x; n }",
        "fn f(P: P) {}",
        "fn f(x: P) { let g = |P: P| (); g(x); }",
        "fn f(x: m::Q) { let R = x; }",
        "impl P { pub fn done(self) { let P = self; } }",
    ]
    .iter()
    .enumerate()
    {
        let program = format!("{UNIT}{code}\nfn main() {{}}\n");
        let said = said_by("check", &format!("unit-{at}"), &program);
        assert_eq!(said, "OK\n", "{code}");
    }
}

#[test]
fn a_struct_taken_apart_in_a_pattern_leaves_nothing_on_the_other_way() {
    let program = "#[linear]\npub struct T { id: u64 }\n#[linear]\npub struct S(u64);\n";
    for (at, (code, is_fine)) in [
        (
            "fn f(x: Option<T>) -> u64 { if let Some(T { id }) = x { id } else { 0 } }",
            true,
        ),
        (
            "fn f(x: Result<S, u64>) -> u64 { let Ok(S(n)) = x else { return 0 }; n }",
            true,
        ),
        (
            "fn f(x: Option<S>) -> u64 { match x { Some(S(n)) => n, _ => 0 } }",
            true,
        ),
        // Another number is still in it.
        (
            "fn f(x: Option<T>) { if let Some(T { id: 0 }) = x {} }",
            false,
        ),
        (
            "fn f(x: Option<S>) -> u64 { match x { Some(S(0)) => 1, _ => 0 } }",
            false,
        ),
    ]
    .iter()
    .enumerate()
    {
        let program = format!("{program}{code}\nfn main() {{}}\n");
        let said = said_by("check", &format!("way-{at}"), &program);
        assert_eq!(said == "OK\n", *is_fine, "{code}: {said}");
        assert!(
            *is_fine || said.contains("error[E0201] main.rsfx:5: "),
            "{code}: {said}"
        );
    }
}

#[test]
fn another_name_binds_a_linear_value_and_does_not_take_it_apart() {
    for (at, (code, name)) in [
        // A new variable for Rust, too: a struct with braces is no value.
        ("fn f(x: B) { let B = x; }", "`B: B`"),
        ("fn f(x: P) { let p = x; }", "`p: P`"),
        ("fn f(x: P) { let P @ _ = x; }", "`P: P`"),
        ("fn f(b: bool, x: P) { if b { let P = x; } }", "`x: P`"),
    ]
    .iter()
    .enumerate()
    {
        let program = format!("{UNIT}{code}\nfn main() {{}}\n");
        let said = said_by("check", &format!("name-{at}"), &program);
        assert!(
            said.starts_with("error[E0201] main.rsfx:7: ") && said.contains(name),
            "{code}: {said}"
        );
    }
}
