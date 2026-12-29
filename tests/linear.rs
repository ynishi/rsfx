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
const TWICE: &str = "#[linear]\npub struct T { id: u64 }\n#[linear]\npub struct G(std::marker::PhantomData<u8>);\npub struct H { g: G }\nfn eat(t: T) -> u64 { let T { id } = t; id }\nfn done(g: G) { let G(_) = g; }\npub trait Go { const N: fn(T) -> u64 = eat; fn go(&self, t: T) -> u64; }\npub struct A;\n#[linear]\npub struct U;\nfn end(u: U) { let U = u; }\n";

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
        "fn f(u: U) { let U = u; let U = u; }",
        "fn f(u: U) { let U = u; end(u); }",
        "fn f(u: U) { match u { U => end(u) } }",
        "fn f(b: Box<T>) -> u64 { let T { id } = *b; eat(*b) + id }",
        "fn f(t: T) -> u64 { let T { id } = t else { return 0 }; eat(t) + id }",
        // No statement starts with these.
        "fn f(t: T) -> u64 { 1 + match t { T { id } => eat(t) + id } }",
        "fn f(t: T) -> u64 { if false { 0 } else if let T { id } = t { eat(t) + id } else { 1 } }",
        // Rust that rsfx passes on.
        "impl Go for A { fn go(&self, t: T) -> u64 { let T { id } = t; eat(t) + id } }",
        "pub trait Has { fn has(&self, t: T) -> u64 { let T { id } = t; eat(t) + id } }",
        "#[effect]\npub trait Port { fn port(&self, t: T) -> u64 { let T { id } = t; eat(t) + id } }",
        "static F: fn(T) -> u64 = |t| { let T { id } = t; eat(t) + id };",
        "impl Go for A { const N: fn(T) -> u64 = |t| { let T { id } = t; eat(t) + id }; fn go(&self, t: T) -> u64 { eat(t) } }",
        "impl Go for A { const N: fn(T) -> u64 = |t| { let T { id } = t; eat(t) + id }; fn go(&self, t: T) -> u64 with {} { eat(t) } }",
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
                .any(|start| said.contains(start)),
            "{code}: {said}"
        );
    }
}

#[test]
fn a_linear_struct_that_is_used_once_on_each_way_is_fine() {
    for (at, code) in [
        "fn f(t: T) -> u64 { let T { ref id } = t; *id }",
        "fn f(t: T) -> u64 { match t { T { ref id } => *id } }",
        "fn f(t: T) -> u64 { let id = match t { T { ref id } => id }; *id }",
        "fn f(mut t: T) -> u64 { t.id += 1; let T { ref mut id } = t; *id += 1; *id }",
        "fn f(t: T, u: U) -> u64 { let U = u; let T { id } = t; id }",
        "fn f(b: Box<T>) -> u64 { let T { id } = *b; id }",
        "#[allow(irrefutable_let_patterns)]\nfn f(t: T) -> u64 { let T { id } = t else { return 0 }; id }",
        "fn f(t: T) -> u64 { 1 + match t { T { id } => id } }",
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

/// It is let go at the end of the block, as if it still stood where it was.
#[test]
fn a_struct_that_is_taken_apart_is_dropped_no_sooner() {
    let program = r#"use std::cell::Cell;
#[linear]
struct Locked<'a> { id: u64, held: &'a Cell<bool> }
impl Drop for Locked<'_> { fn drop(&mut self) { self.held.set(false); } }
fn by_let(l: Locked, held: &Cell<bool>) -> (u64, bool) { let Locked { id, .. } = l; (id, held.get()) }
fn by_match(l: Locked, held: &Cell<bool>) -> (u64, bool) { let id = match l { Locked { id, .. } => id }; (id, held.get()) }
fn main() with { Console } {
    let held = Cell::new(true);
    println!("{:?}", by_let(Locked { id: 1, held: &held }, &held));
    held.set(true);
    println!("{:?} {}", by_match(Locked { id: 2, held: &held }, &held), held.get());
}
"#;
    assert_eq!(
        said_by("run", "drop", program),
        "(1, true)\n(2, true) false\n"
    );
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
        let __rsfx_taken = t; let T { id } = __rsfx_taken;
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
    // With the line it is said on, behind the 10 lines above and the mark.
    for (at, (held, line, what)) in [
        ("pub struct G { n: u64 }", 12, "holds `u64` in `n`"),
        (
            "pub struct G {\n    p: P,\n    n: u64,\n}",
            14,
            "holds `u64` in `n`",
        ),
        ("pub struct G((), String);", 12, "holds `String` in `1`"),
        ("pub struct G<T>(T);", 12, "holds `T` in `0`"),
        ("pub struct G<P>(P);", 12, "holds `P` in `0`"),
        ("pub struct G([u8; 0]);", 12, "holds `[u8; 0]` in `0`"),
        ("pub struct G(&'static P);", 12, "holds `&'static P` in `0`"),
        ("pub struct G(Lent);", 12, "holds `Lent` in `0`"),
        ("pub struct G(Option<P>);", 12, "holds `Option<P>` in `0`"),
        ("pub struct G(fn() -> P);", 12, "holds `fn() -> P` in `0`"),
        // None says of itself that it is nothing at run time.
        ("pub struct G(L);", 12, "holds `L` in `0`"),
        ("pub struct G(E);", 12, "holds `E` in `0`"),
        ("pub struct G(H);", 12, "holds `H` in `0`"),
        (
            "pub struct G;\nimpl Drop for G { fn drop(&mut self) {} }",
            13,
            "has an `impl Drop`",
        ),
        (
            "pub struct G;\nuse std::ops::Drop as D;\nimpl D for G { fn drop(&mut self) {} }",
            14,
            "has an `impl Drop`",
        ),
        (
            "pub struct G;\nfn f() {\n    impl Drop for G { fn drop(&mut self) {} }\n}",
            14,
            "has an `impl Drop`",
        ),
        (
            "pub struct G;\nimpl E { fn f() {\n    impl Drop for G { fn drop(&mut self) {} }\n} }",
            14,
            "has an `impl Drop`",
        ),
        (
            "pub struct G;\nconst _: () = { impl Drop for G { fn drop(&mut self) {} } };",
            13,
            "has an `impl Drop`",
        ),
        (
            "pub struct G;\nimpl Drop for G { fn drop(&mut self) with {} {} }",
            13,
            "has an `impl Drop`",
        ),
    ]
    .iter()
    .enumerate()
    {
        let program = format!("{start}#[linear(ghost)]\n{held}\nfn main() {{}}\n");
        let said = said_by("check", &format!("something-{at}"), &program);
        assert!(
            said.starts_with(&format!("error[E0205] main.rsfx:{line}: ghost `G` {what}")),
            "{held}: {said}"
        );
    }
}

/// A name alone does not say which struct or trait it is.
#[test]
fn a_ghost_is_told_from_what_has_its_name_in_another_module() {
    let ghost = "mod a { #[linear(ghost)] pub struct Q; }\nmod b {\n    pub struct Q(pub u64);\n    #[linear(ghost)] pub struct X(pub Q);\n}\nfn main() {}\n";
    let said = said_by("check", "own-ghost", ghost);
    assert!(
        said.contains("error[E0205] main.rsfx:4: ghost `X` holds `Q` in `0`"),
        "{said}"
    );

    let own = "mod m { pub struct PhantomData(pub u64); }\nuse m::PhantomData;\n#[linear(ghost)]\npub struct G(PhantomData);\nfn main() {}\n";
    let said = said_by("check", "own-phantom", own);
    assert!(said.starts_with("error[E0205] main.rsfx:4: "), "{said}");

    for (name, program) in [
        (
            "std-phantom",
            "mod m { pub struct PhantomData(pub u64); }\n#[linear(ghost)]\npub struct G(std::marker::PhantomData<u8>);\nfn main() {}\n",
        ),
        (
            "own-drop",
            "mod m { pub trait Drop { fn go(&self); } }\n#[linear(ghost)]\npub struct G;\nimpl m::Drop for G { fn go(&self) {} }\nfn main() {}\n",
        ),
        (
            "far-ghost",
            "mod a { #[linear(ghost)] pub struct Q; }\nmod b { use super::a::Q as R; #[linear(ghost)] pub struct X { r: R, q: crate::a::Q } }\nfn main() {}\n",
        ),
        (
            "glob-ghost",
            "#[linear(ghost)]\npub struct G;\nmod m { use super::*; #[linear(ghost)] pub struct H(G); }\nfn main() {}\n",
        ),
    ] {
        assert_eq!(said_by("check", name, program), "OK\n", "{name}");
    }
}

#[test]
fn a_ghost_struct_is_taken_apart_by_its_name_and_has_no_size() {
    let program = "#[linear(ghost)]\npub struct Checked;\n#[linear(ghost)]\npub struct WarningsEmitted;\npub fn check(src: &str) -> (Checked, WarningsEmitted) { let _ = src; (Checked, WarningsEmitted) }\npub fn lower(src: &str, proof: Checked) -> String { let Checked = proof; src.to_string() }\npub fn flush_warnings(done: WarningsEmitted) { let WarningsEmitted = done; }\nfn main() with { Console } {\n    let (proof, done) = check(\"a\");\n    flush_warnings(done);\n    println!(\"{} {}\", lower(\"a\", proof), std::mem::size_of::<(Checked, WarningsEmitted)>());\n}\n";
    assert_eq!(said_by("run", "by-name", program), "a 0\n");
}

/// A linear struct on the first 2 lines, to implement traits for.
const PROOF: &str = "#[linear]\npub struct Proof;\n";

/// The body of an `impl Clone`, which `BODY` stands for.
const BODY: &str = "{ fn clone(&self) -> Self { todo!() } }";

/// What is said of an `impl` of `Clone` or `Copy`.
fn not_implemented(line: usize, of: &str) -> String {
    format!(
        "error[E0202] main.rsfx:{line}: linear struct `Proof` must not implement `{of}`: its value could be used more than once"
    )
}

#[test]
fn a_linear_struct_is_not_cloned_or_copied_by_an_impl() {
    for (at, (code, line, of)) in [
        ("impl Clone for Proof BODY", 3, "Clone"),
        ("impl Copy for Proof {}", 3, "Copy"),
        ("impl std::clone::Clone for Proof BODY", 3, "Clone"),
        ("impl core::marker::Copy for Proof {}", 3, "Copy"),
        ("impl std::prelude::v1::Clone for Proof BODY", 3, "Clone"),
        ("use std::clone::Clone as Dup;\nimpl Dup for Proof BODY", 4, "Clone"),
        ("mod m {\n    use super::*;\n    impl Clone for Proof BODY\n}", 5, "Clone"),
        ("type Alias = Proof;\nimpl Clone for Alias BODY", 4, "Clone"),
        (
            "mod m {\n    type C = super::Proof;\n    impl std::clone::Clone for C BODY\n}",
            5,
            "Clone",
        ),
        (
            "fn f() {\n    use std::clone::Clone as Dup;\n    impl Dup for Proof BODY\n}",
            5,
            "Clone",
        ),
        (
            "fn f() {\n    type Alias = Proof;\n    impl Clone for Alias BODY\n}",
            5,
            "Clone",
        ),
        (
            "mod m {\n    fn f() {\n        use super::*;\n        impl Clone for Proof BODY\n    }\n}",
            6,
            "Clone",
        ),
        // From another module.
        ("mod m {\n    impl Clone for crate::Proof BODY\n}", 4, "Clone"),
        (
            "mod g {\n    #[linear]\n    pub struct Proof<T>(std::marker::PhantomData<T>);\n    impl<T> Clone for Proof<T> BODY\n}",
            6,
            "Clone",
        ),
        ("impl Clone for (Proof) BODY", 3, "Clone"),
        ("fn f() {\n    impl Clone for Proof BODY\n}", 4, "Clone"),
        (
            "struct E;\nimpl E {\n    fn f() {\n        impl Clone for Proof BODY\n    }\n}",
            6,
            "Clone",
        ),
        ("const _: () = {\n    impl Clone for Proof BODY\n};", 4, "Clone"),
        (
            "struct E;\nimpl E {\n    const A: () = {\n        impl Clone for Proof BODY\n    };\n}",
            6,
            "Clone",
        ),
        (
            "impl Clone for Proof {\n    fn clone(&self) -> Self with {} { todo!() }\n}",
            3,
            "Clone",
        ),
        // A glob brings nothing that is private where it leads.
        ("mod m { trait Clone {} }\nuse m::*;\nimpl Clone for Proof BODY", 5, "Clone"),
        (
            "mod m { trait Clone {} }\nfn f() {\n    use m::*;\n    impl Clone for Proof BODY\n}",
            6,
            "Clone",
        ),
        (
            "mod a { struct Proof; }\nmod b {\n    use crate::a::*;\n    use crate::*;\n    impl Clone for Proof BODY\n}",
            7,
            "Clone",
        ),
        // What a `type` stands for may be private where the `type` is not.
        (
            "mod m {\n    #[linear]\n    struct Proof;\n    pub type Alias = Proof;\n}\nuse m::*;\nimpl Clone for Alias BODY",
            9,
            "Clone",
        ),
        // A block comes before what is around it.
        (
            "trait Clone {}\nfn f() {\n    use std::clone::*;\n    impl Clone for Proof BODY\n}",
            6,
            "Clone",
        ),
        (
            "fn f() {\n    trait Clone {}\n    {\n        use std::clone::*;\n        impl Clone for Proof BODY\n    }\n}",
            7,
            "Clone",
        ),
        // A module inside of a function sees only what it has itself.
        (
            "fn f() {\n    mod m {\n        use super::*;\n        impl Clone for Proof BODY\n    }\n}",
            6,
            "Clone",
        ),
        (
            "mod n {\n    use super::Proof;\n    fn f() {\n        mod m {\n            use super::Proof;\n            impl Clone for Proof BODY\n        }\n    }\n}",
            8,
            "Clone",
        ),
        (
            "trait Clone {}\nfn f() {\n    struct Proof;\n    mod m {\n        use crate::Proof;\n        impl Clone for Proof BODY\n    }\n}",
            8,
            "Clone",
        ),
    ]
    .iter()
    .enumerate()
    {
        let code = code.replace("BODY", BODY);
        let program = format!("{PROOF}{code}\nfn main() {{}}\n");
        let said = said_by("check", &format!("copy-{at}"), &program);
        assert!(
            said.starts_with(&not_implemented(*line, of)),
            "{code}: {said}"
        );
    }

    let program =
        format!("{PROOF}impl Clone for Proof {BODY}\nimpl Copy for Proof {{}}\nfn main() {{}}\n");
    let said = said_by("check", "copy-both", &program);
    for one in [not_implemented(3, "Clone"), not_implemented(4, "Copy")] {
        assert!(said.contains(&one), "{one}: {said}");
    }

    for (at, mark) in ["ghost", "or_error", "ghost, or_error"].iter().enumerate() {
        let program = format!(
            "#[linear({mark})]\npub struct Proof;\nimpl Clone for Proof {BODY}\nfn main() {{}}\n"
        );
        let said = said_by("check", &format!("copy-mark-{at}"), &program);
        assert!(
            said.starts_with(&not_implemented(3, "Clone")),
            "{mark}: {said}"
        );
    }
}

/// A `derive` names a macro, which a `use` may give another name, and no trait hides.
#[test]
fn a_linear_struct_derives_no_clone_by_any_name() {
    for (at, (program, line)) in [
        ("use std::clone::Clone as Dup;\n#[linear]\n#[derive(Dup)]\npub struct P;\n", 2),
        (
            "use std::marker::Copy as Dup;\nmod m {\n    use super::*;\n    #[linear]\n    #[derive(Dup)]\n    pub struct P;\n}\n",
            4,
        ),
        ("trait Clone {}\n#[linear]\n#[derive(Clone)]\npub struct P;\n", 2),
        (
            "mod m { pub trait Clone {} }\nuse m::Clone;\n#[linear]\n#[derive(Clone)]\npub struct P;\n",
            3,
        ),
        (
            "mod m { pub trait Clone {} }\nuse m::*;\n#[linear]\n#[derive(Clone)]\npub struct P;\n",
            3,
        ),
    ]
    .iter()
    .enumerate()
    {
        let program = format!("{program}fn main() {{}}\n");
        let said = said_by("check", &format!("copy-derive-{at}"), &program);
        let start = format!("error[E0202] main.rsfx:{line}: linear struct `P` must not derive");
        assert!(said.starts_with(&start), "{program}: {said}");
    }
}

#[test]
fn an_impl_of_a_trait_of_the_program_or_for_another_struct_is_fine() {
    for (at, code) in [
        "trait Clone {}\nimpl Clone for Proof {}",
        "fn f() {\n    trait Clone {}\n    impl Clone for Proof {}\n}",
        "mod m { pub trait Clone {} }\nuse m::Clone;\nimpl Clone for Proof {}",
        "mod m { pub trait Clone {} }\nuse m::*;\nimpl Clone for Proof {}",
        "mod m { pub trait Clone {} }\nfn f() {\n    use m::*;\n    impl Clone for Proof {}\n}",
        "mod m {\n    pub struct Proof;\n    impl Clone for Proof { fn clone(&self) -> Self { Proof } }\n}",
        "fn f() {\n    struct Proof;\n    impl Clone for Proof { fn clone(&self) -> Self { Proof } }\n}",
        "mod m { pub(crate) trait Clone {} }\nuse m::*;\nimpl Clone for Proof {}",
        "mod m {\n    trait Clone {}\n    mod n {\n        use super::*;\n        impl Clone for crate::Proof {}\n    }\n}",
        "fn f() {\n    union Proof { a: u8 }\n    impl Clone for Proof { fn clone(&self) -> Self { Proof { a: 0 } } }\n}",
        "mod m {\n    use super::*;\n    pub union Proof { a: u8 }\n    impl Clone for Proof { fn clone(&self) -> Self { Proof { a: 0 } } }\n}",
        "fn f() {\n    mod m {\n        pub struct Proof;\n        impl Clone for Proof { fn clone(&self) -> Self { Proof } }\n    }\n}",
    ]
    .iter()
    .enumerate()
    {
        let program = format!("{PROOF}{code}\nfn main() {{}}\n");
        let said = said_by("check", &format!("copy-own-{at}"), &program);
        assert_eq!(said, "OK\n", "{code}");
    }
}

#[test]
fn an_impl_drop_for_a_ghost_is_found_by_the_names_where_it_stands() {
    let ghost = "#[linear(ghost)]\npub struct G;\n";
    for (at, (code, line)) in [
        (
            "mod m {\n    use super::*;\n    impl Drop for G { fn drop(&mut self) {} }\n}",
            5,
        ),
        (
            "fn f() {\n    use G as H;\n    impl Drop for H { fn drop(&mut self) {} }\n}",
            5,
        ),
        (
            "fn f() {\n    type H = G;\n    impl Drop for H { fn drop(&mut self) {} }\n}",
            5,
        ),
        (
            "struct E;\nimpl E {\n    const A: () = {\n        impl Drop for G { fn drop(&mut self) {} }\n    };\n}",
            6,
        ),
        ("impl Drop for (G) { fn drop(&mut self) {} }", 3),
        (
            "mod m { trait Drop {} }\nuse m::*;\nimpl Drop for G { fn drop(&mut self) {} }",
            5,
        ),
    ]
    .iter()
    .enumerate()
    {
        let program = format!("{ghost}{code}\nfn main() {{}}\n");
        let said = said_by("check", &format!("drop-found-{at}"), &program);
        let start = format!("error[E0205] main.rsfx:{line}: ghost `G` has an `impl Drop`");
        assert!(said.starts_with(&start), "{code}: {said}");
    }

    for (at, code) in [
        "mod m { pub trait Drop {} }\nuse m::*;\nimpl Drop for G {}",
        "fn f() {\n    trait Drop {}\n    impl Drop for G {}\n}",
        "fn f() {\n    struct G;\n    impl Drop for G { fn drop(&mut self) {} }\n}",
    ]
    .iter()
    .enumerate()
    {
        let program = format!("{ghost}{code}\nfn main() {{}}\n");
        let said = said_by("check", &format!("drop-own-{at}"), &program);
        assert_eq!(said, "OK\n", "{code}");
    }
}
