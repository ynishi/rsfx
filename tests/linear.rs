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

/// A linear struct whose field is `Copy`, one with nothing to bind, and one that holds another.
const TWICE: &str = "#[linear]\npub struct T { id: u64 }\n#[linear]\npub struct G(std::marker::PhantomData<u8>);\npub struct H { g: G }\nfn eat(t: T) -> u64 { let T { id } = t; id }\nfn done(g: G) { let G(_) = g; }\npub trait Go { fn go(&self, t: T) -> u64; }\npub struct A;\n";

/// Rust moves nothing where a pattern binds only what is `Copy`, and would let each of these pass.
#[test]
fn a_linear_struct_taken_apart_is_used_up() {
    for (at, code) in [
        "fn f(t: T) -> u64 { let T { id } = t; eat(t) + id }",
        "fn f(t: T) -> u64 { let T { id } = t; let T { id: j } = t; id + j }",
        "fn f(t: T) -> u64 { let T { id } = t; t.id + id }",
        "fn f(t: T) -> u64 { match t { T { id } => eat(t) + id } }",
        "fn f(t: T) -> u64 { if let T { id } = t { return eat(t) + id; } 0 }",
        "fn f(g: G) -> u64 { let mut s = 0; loop { let G(_) = g; s += 1; if s > 2 { break; } } s }",
        "fn f(g: G) -> u64 { let mut s = 0; loop { let G(_) = g; s += 1; if s > 2 { return s; } } }",
        "fn f(g: G) { let mut s = 0; let mut c = || { let G(_) = g; s += 1; }; c(); c(); }",
        "fn f(g: G) { (0..3).for_each(|_| { let G(_) = g; }); }",
        "fn f(h: H) { let G(_) = h.g; let G(_) = h.g; let H { g } = h; done(g); }",
        "impl T { fn f(self) -> u64 { let T { id } = self; eat(self) + id } }",
        // Rust that rsfx passes on.
        "impl Go for A { fn go(&self, t: T) -> u64 { let T { id } = t; eat(t) + id } }",
        "pub trait Has { fn has(&self, t: T) -> u64 { let T { id } = t; eat(t) + id } }",
        "#[effect]\npub trait Port { fn port(&self, t: T) -> u64 { let T { id } = t; eat(t) + id } }",
        "fn f() { fn inner(t: T) -> u64 { let T { id } = t; eat(t) + id } }",
    ]
    .iter()
    .enumerate()
    {
        let program = format!("{TWICE}{code}\nfn main() {{}}\n");
        let said = said_by("check", &format!("twice-{at}"), &program);
        assert!(
            ["error[E0382] main.rsfx:1", "error[E0507] main.rsfx:1"]
                .iter()
                .any(|start| said.starts_with(start)),
            "{code}: {said}"
        );
    }
}

#[test]
fn a_linear_struct_that_is_used_once_on_each_way_is_fine() {
    for (at, code) in [
        "fn f(t: T) -> u64 { let T { ref id } = t; *id }",
        "fn f(t: T) -> u64 { match t { T { ref id } => *id } }",
        "fn f(t: T, b: bool) -> u64 { if b { let T { id } = t; id } else { eat(t) } }",
        "fn f(mut t: T) -> u64 { let T { id } = t; t = T { id }; eat(t) }",
        "fn f(t: T) -> u64 { loop { let T { id } = t; return id; } }",
        // The value is still there where the pattern did not match.
        "fn f(t: T) -> u64 { match t { T { id: 0 } => 0, _ => eat(t) } }",
        "fn f(t: T) -> u64 { match t { T { id: 0 } => 0, t => eat(t) } }",
        "fn f(t: T) -> u64 { if let T { id: 0 } = t { 0 } else { eat(t) } }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(x: Option<T>) -> u64 { match x { None => u(x), Some(t) => eat(t) } }",
        "fn f(x: Result<T, u64>) -> u64 { match x { Err(n) => n, Ok(T { id }) => id } }",
        // It is only looked at.
        "impl H { fn f(&self) -> u64 { let G(_) = self.g; 1 } }",
        "fn f(t: &T) -> u64 { let T { id } = t; *id }",
        "impl T { const fn f(self) -> u64 { let T { id } = self; id } }",
        "impl Go for A { fn go(&self, t: T) -> u64 { let T { id } = t; id } }",
    ]
    .iter()
    .enumerate()
    {
        let program = format!("#![deny(warnings)]\n#![allow(dead_code)]\n{TWICE}{code}\nfn main() {{}}\n");
        let said = said_by("check", &format!("once-{at}"), &program);
        assert_eq!(said, "OK\n", "{code}");
    }
}

#[test]
fn what_is_taken_apart_is_moved_in_the_rust_that_is_made() {
    let program = "#[linear]\nstruct T { id: u64 }\nstruct P { id: u64 }\nfn f(t: T, p: P) -> u64 {\n    let T { id } = t;\n    let P { id: n } = p;\n    id + n\n}\n";
    insta::assert_snapshot!(said_by("emit-rust", "emitted", program), @r"
    // Generated by rsfx compiler
    #![allow(non_snake_case, clippy::blocks_in_conditions, clippy::borrow_deref_ref)]
    struct T { id: u64 }

    struct P { id: u64 }

    fn f(t: T, p: P) -> u64 {
        let T { id } = { t };
        let P { id: n } = p;
        id + n
    }
    ");
}

/// Two steps that have to be followed by another, as proofs.
const STEPS: &str = include_str!("../examples/proof_pipeline.rsfx");

#[test]
fn a_ghost_is_a_proof_that_is_used_once() {
    assert_eq!(said_by("check", "steps", STEPS), "OK\n");
    let ran = said_by("run", "steps-run", STEPS);
    assert!(
        ran.starts_with("warning: 1 line(s) without a value\n"),
        "{ran}"
    );
    let rust = said_by("emit-rust", "steps-emitted", STEPS);
    assert!(
        !rust.contains("ghost)") && rust.contains("pub struct Checked(());"),
        "{rust}"
    );

    let lost = STEPS.replace("    flush(warnings, found);\n", "");
    let said = said_by("check", "steps-lost", &lost);
    assert!(
        said.contains("error[E0201]") && said.contains("`found: Unreported`"),
        "{said}"
    );

    let twice = STEPS.replace(
        "    flush(warnings, found);\n",
        "    flush(warnings, found);\n    flush(warnings, found);\n",
    );
    let said = said_by("check", "steps-twice", &twice);
    assert!(said.starts_with("error[E0382]"), "{said}");
}

#[test]
fn a_ghost_may_be_dropped_on_an_error_where_it_says_so() {
    let code = |mark: &str| {
        format!(
            "{mark}\nstruct P;\nfn read(n: u64) -> Result<u64, u64> {{ if n > 1 {{ Err(n) }} else {{ Ok(n) }} }}\nfn f(p: P, n: u64) -> Result<u64, u64> {{ let n = read(n)?; let P = p; Ok(n) }}\nfn main() {{}}\n"
        )
    };
    let said = said_by("check", "error-kept", &code("#[linear(ghost)]"));
    assert!(said.starts_with("error[E0201] main.rsfx:4: "), "{said}");
    let said = said_by(
        "check",
        "error-dropped",
        &code("#[linear(ghost, or_error)]"),
    );
    assert_eq!(said, "OK\n");
}

#[test]
fn a_ghost_holds_nothing_at_run_time() {
    let start = "use std::marker::PhantomData;\nuse std::marker::PhantomData as Of;\n#[linear(ghost)]\npub struct P;\n#[linear]\npub struct L;\npub struct E;\npub struct H { p: P }\ntype Alias = P;\ntype Lent = &'static P;\n";
    for (at, held) in [
        "pub struct G;",
        "pub struct G {}",
        "pub struct G(());",
        "pub struct G<T>(PhantomData<T>);",
        "pub struct G<T> { a: Of<fn() -> T>, b: core::marker::PhantomData<T> }",
        "pub struct G { p: P, q: Alias }",
    ]
    .iter()
    .enumerate()
    {
        let program = format!("{start}#[linear(ghost)]\n{held}\nfn main() {{}}\n");
        let said = said_by("check", &format!("nothing-{at}"), &program);
        assert_eq!(said, "OK\n", "{held}");
    }
    for (at, (held, ty)) in [
        ("pub struct G { n: u64 }", "holds `u64` in `n`"),
        ("pub struct G((), String);", "holds `String` in `1`"),
        ("pub struct G<T>(T);", "holds `T` in `0`"),
        ("pub struct G<P>(P);", "holds `P` in `0`"),
        ("pub struct G([u8; 0]);", "holds `[u8; 0]` in `0`"),
        ("pub struct G(&'static P);", "holds `&'static P` in `0`"),
        ("pub struct G(Lent);", "holds `Lent` in `0`"),
        ("pub struct G(Option<P>);", "holds `Option<P>` in `0`"),
        ("pub struct G(fn() -> P);", "holds `fn() -> P` in `0`"),
        // Neither says of itself that it is nothing at run time.
        ("pub struct G(L);", "holds `L` in `0`"),
        ("pub struct G(E);", "holds `E` in `0`"),
        ("pub struct G(H);", "holds `H` in `0`"),
        (
            "pub struct G;\nimpl Drop for G { fn drop(&mut self) {} }",
            "has an `impl Drop`",
        ),
    ]
    .iter()
    .enumerate()
    {
        let program = format!("{start}#[linear(ghost)]\n{held}\nfn main() {{}}\n");
        let said = said_by("check", &format!("something-{at}"), &program);
        assert!(
            said.starts_with("error[E0205] main.rsfx:12: ghost `G` ")
                || said.starts_with("error[E0205] main.rsfx:13: ghost `G` "),
            "{held}: {said}"
        );
        assert!(said.contains(ty), "{held}: {said}");
    }
    let own = "mod m { pub struct PhantomData(pub u64); }\nuse m::PhantomData;\n#[linear(ghost)]\npub struct G(PhantomData);\nfn main() {}\n";
    let said = said_by("check", "own-phantom", own);
    assert!(said.starts_with("error[E0205] main.rsfx:4: "), "{said}");
}

#[test]
fn a_ghost_struct_is_taken_apart_by_its_name_and_has_no_size() {
    let program = "#[linear(ghost)]\npub struct Checked;\n#[linear(ghost)]\npub struct WarningsEmitted;\npub fn check(src: &str) -> (Checked, WarningsEmitted) { let _ = src; (Checked, WarningsEmitted) }\npub fn lower(src: &str, proof: Checked) -> String { let Checked = proof; src.to_string() }\npub fn flush_warnings(done: WarningsEmitted) { let WarningsEmitted = done; }\nfn main() with { Console } {\n    let (proof, done) = check(\"a\");\n    flush_warnings(done);\n    println!(\"{} {}\", lower(\"a\", proof), std::mem::size_of::<(Checked, WarningsEmitted)>());\n}\n";
    assert_eq!(said_by("run", "by-name", program), "a 0\n");
}
