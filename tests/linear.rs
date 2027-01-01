//! `#[linear]` structs through `rsfx check` and `rsfx run`: rsfx reports values that are never
//! consumed, and rustc reports values that are used twice.

use std::path::Path;
use std::process::Command;

/// Runs `rsfx <command>` on a program and returns its output.
fn run_rsfx(command: &str, name: &str, program: &str) -> String {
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

/// `struct P;`, which its name alone destructures as a pattern, and `struct B {}`, which it does
/// not.
const UNIT_STRUCTS: &str = "#[linear]\npub struct P;\n#[linear]\npub struct B {}\nmod m { #[linear] pub struct Q; }\nuse m::Q as R;\n";

#[test]
fn a_unit_struct_name_pattern_destructures_it() {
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
        let program = format!("{UNIT_STRUCTS}{code}\nfn main() {{}}\n");
        let output = run_rsfx("check", &format!("unit-{at}"), &program);
        assert_eq!(output, "OK\n", "{code}");
    }
}

#[test]
fn a_refutable_destructure_must_leave_no_linear_value_unconsumed() {
    let program = "#[linear]\npub struct T { id: u64 }\n#[linear]\npub struct S(u64);\n";
    for (at, (code, is_accepted)) in [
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
        // Values with another number are not destructured.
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
        let output = run_rsfx("check", &format!("way-{at}"), &program);
        assert_eq!(output == "OK\n", *is_accepted, "{code}: {output}");
        assert!(
            *is_accepted || output.contains("error[E0201] main.rsfx:5: "),
            "{code}: {output}"
        );
    }
}

#[test]
fn a_binding_pattern_does_not_destructure_a_linear_value() {
    for (at, (code, name)) in [
        // A new variable in Rust, too: the name of a struct with braces is not a constant.
        ("fn f(x: B) { let B = x; }", "`B: B`"),
        ("fn f(x: P) { let p = x; }", "`p: P`"),
        ("fn f(x: P) { let P @ _ = x; }", "`P: P`"),
        ("fn f(b: bool, x: P) { if b { let P = x; } }", "`x: P`"),
    ]
    .iter()
    .enumerate()
    {
        let program = format!("{UNIT_STRUCTS}{code}\nfn main() {{}}\n");
        let output = run_rsfx("check", &format!("name-{at}"), &program);
        assert!(
            output.starts_with("error[E0201] main.rsfx:7: ") && output.contains(name),
            "{code}: {output}"
        );
    }
}

/// A linear struct whose field is `Copy`, one with nothing to bind, and a struct that holds
/// another.
const CONSUME_PRELUDE: &str = "#[linear]\npub struct T { id: u64 }\n#[linear]\npub struct G(std::marker::PhantomData<u8>);\npub struct H { g: G }\nfn eat(t: T) -> u64 { let T { id } = t; id }\nfn done(g: G) { let G(_) = g; }\npub trait Go { const N: fn(T) -> u64 = eat; fn go(&self, t: T) -> u64; }\npub struct A;\n#[linear]\npub struct U;\nfn end(u: U) { let U = u; }\n";

/// Rust moves nothing when a pattern binds only `Copy` values, and would accept each of these.
#[test]
fn destructuring_consumes_a_linear_struct() {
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
        // The `match` or `if let` does not start a statement.
        "fn f(t: T) -> u64 { 1 + match t { T { id } => eat(t) + id } }",
        "fn f(t: T) -> u64 { if false { 0 } else if let T { id } = t { eat(t) + id } else { 1 } }",
        // Items that rsfx passes through as plain Rust.
        "impl Go for A { fn go(&self, t: T) -> u64 { let T { id } = t; eat(t) + id } }",
        "pub trait Has { fn has(&self, t: T) -> u64 { let T { id } = t; eat(t) + id } }",
        "#[effect]\npub trait Port { fn port(&self, t: T) -> u64 { let T { id } = t; eat(t) + id } }",
        "static F: fn(T) -> u64 = |t| { let T { id } = t; eat(t) + id };",
        "impl Go for A { const N: fn(T) -> u64 = |t| { let T { id } = t; eat(t) + id }; fn go(&self, t: T) -> u64 { eat(t) } }",
        "impl Go for A { const N: fn(T) -> u64 = |t| { let T { id } = t; eat(t) + id }; fn go(&self, t: T) -> u64 with {} { eat(t) } }",
        "fn f() { fn inner(t: T) -> u64 { let T { id } = t; eat(t) + id } }",
        // The struct pattern is nested in another pattern, or is refutable.
        "fn f(t: T) -> u64 { match t { T { id: 0 } => eat(t), _ => eat(t) } }",
        "fn f(t: (T, u64)) -> u64 { let (T { id }, n) = t; eat(t.0) + id + n }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(t: Option<T>) -> u64 { let n = match t { Some(T { id }) => id, None => 0 }; u(t) + n }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(t: Option<T>) -> u64 { if let Some(T { id }) = t { return u(t) + id; } 0 }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(t: Option<T>) -> u64 { let mut n = 0; if let Some(T { id }) = t { n = id; } u(t) + n }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(t: Option<T>) -> u64 { if let Some(T { id }) = t && id > 3 { id } else { u(t) } }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(t: Option<T>) -> u64 { let Some(T { id }) = t else { return 0 }; u(t) + id }",
        "fn f(t: Option<T>) -> u64 { let c = || match t { Some(T { id }) => id, None => 0 }; c() + c() }",
        "pub enum E { A(T), B }\nfn go(e: E) -> u64 { match e { E::A(t) => eat(t), E::B => 0 } }\nfn f(e: E) -> u64 { let n = match e { E::A(T { id }) => id, E::B => 0 }; go(e) + n }",
        "pub struct W { t: T }\nfn go(w: Option<W>) -> u64 { w.map_or(0, |w| { let W { t } = w; eat(t) }) }\nfn f(x: Option<W>) -> u64 { let n = match x { Some(W { t: T { id } }) => id, None => 0 }; go(x) + n }",
        "fn f(x: (T, T)) -> u64 { let (T { id }, T { id: j }) = x; eat(x.1) + id + j }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(t: Option<T>) -> u64 { let n = match t { Some(T { id }) if id > 3 => id, _ => 0 }; u(t) + n }",
        // A binding inside a variant pattern.
        "pub enum K { A(u64), B }\n#[linear]\npub struct S { k: K }\nfn u(s: Option<S>) -> u64 { s.map_or(0, |s| { let S { .. } = s; 1 }) }\nfn f(s: Option<S>) -> u64 { let n = match s { Some(S { k: K::A(n) }) => n, _ => 0 }; u(s) + n }",
        // Alternatives that differ only in the values they match.
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(x: Option<T>) -> u64 { let n = match x { Some(T { id: 0 }) | Some(T { id: 1 }) => 1, _ => 0 }; n + u(x) }",
        "#[linear]\npub struct N { id: u64, n: u64 }\nfn u(x: Option<N>) -> u64 { x.map_or(0, |x| { let N { id, n } = x; id + n }) }\nfn f(x: Option<N>) -> u64 { let n = match x { Some(N { id: 0, n }) | Some(N { id: 1, n }) => n, _ => 0 }; n + u(x) }",
        // An array has as many elements as its pattern.
        "#[linear]\npub struct S { p: [u64; 2] }\nfn u(x: Option<S>) -> u64 { x.map_or(0, |x| { let S { p } = x; p[0] }) }\nfn f(x: Option<S>) -> u64 { let n = match x { Some(S { p: [a, b] }) => a + b, None => 0 }; n + u(x) }",
        // The struct under a `use` alias.
        "mod m { #[linear] pub struct Q { pub id: u64 } }\nuse m::Q as R;\nfn go(q: R) -> u64 { let R { id } = q; id }\nfn f(q: R) -> u64 { let R { id } = q else { return 0 }; go(q) + id }",
        "mod m { #[linear] pub struct Q { pub id: u64 } }\nuse m::Q as R;\nfn go(q: R) -> u64 { let R { id } = q; id }\nfn f(q: R) -> u64 { let (R { id: 0 } | R { .. }) = q else { return 0 }; go(q) }",
        // In a loop and an inner block, where the point at which the value is dropped is unknown.
        "fn f(x: Option<T>) -> u64 { let mut n = 0; loop { match x { Some(T { id }) => n += id, None => return n } if n > 9 { return n; } } }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(x: (T, u64)) -> u64 { let n = { let (T { id }, n) = x; id + n }; eat(x.0) + n }",
        // A nested function with a parameter that has the name of a variable of the enclosing
        // function.
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(x: &T) -> u64 { fn g(x: Option<T>) -> u64 { let n = match x { Some(T { id }) => id, None => 0 }; n + u(x) } g(None) + x.id }",
    ]
    .iter()
    .enumerate()
    {
        let program = format!("{CONSUME_PRELUDE}{code}\nfn main() {{}}\n");
        let output = run_rsfx("check", &format!("twice-{at}"), &program);
        assert!(
            ["error[E0382] main.rsfx:1", "error[E0507] main.rsfx:1"]
                .iter()
                .any(|start| output.contains(start)),
            "{code}: {output}"
        );
    }
}

#[test]
fn a_linear_struct_used_once_on_each_path_is_accepted() {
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
        // The value is not moved when the pattern does not match.
        "fn f(t: T) -> u64 { match t { T { id: 0 } => 0, _ => eat(t) } }",
        "fn f(t: T) -> u64 { match t { T { id: 0 } => 0, t => eat(t) } }",
        "fn f(t: T) -> u64 { if let T { id: 0 } = t { 0 } else { eat(t) } }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(x: Option<T>) -> u64 { match x { None => u(x), Some(t) => eat(t) } }",
        "fn f(x: Result<T, u64>) -> u64 { match x { Err(n) => n, Ok(T { id }) => id } }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(x: Option<Option<T>>) -> u64 { match x { Some(n) if match n { Some(T { id }) => id > 3, None => false } => u(n), Some(n) => u(n), None => 0 } }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(x: Option<Option<T>>) -> u64 { match x { Some(n) if let Some(T { id: 3 }) = n => u(n), Some(n) => u(n), None => 0 } }",
        // The value is only borrowed.
        "impl H { fn f(&self) -> u64 { let G(_) = self.g; 1 } }",
        "fn f(t: &T) -> u64 { let T { id } = t; *id }",
        "impl T { const fn f(self) -> u64 { let T { id } = self; id } }",
        "impl Go for A { fn go(&self, t: T) -> u64 { let T { id } = t; id } }",
        // Nested in another pattern.
        "fn f(p: (T, u64)) -> u64 { let (T { id }, _) = p; p.1 + id }",
        "#[linear]\npub struct S { name: String }\nfn f(x: Option<S>) -> usize { match x { Some(S { name }) => name.len(), None => 0 } }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(x: Option<T>) -> u64 { match x { Some(T { id: 0 }) => 0, t => u(t) } }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(x: Option<T>) -> u64 { match x { Some(T { id: n @ 1..=5 }) => n, t => u(t) } }",
        "fn f(x: Option<T>) -> u64 {\n    match x {\n        Some(T {\n            id,\n        }) => id,\n        None => 0,\n    }\n}",
        // A reference that escapes the match arm.
        "fn f(x: Option<T>) -> u64 { let n = match x { Some(T { ref id }) => id, None => &0 }; *n }",
        "fn f(x: Option<T>) -> u64 { let n = { match x { Some(T { ref id }) => id, None => &0 } }; *n }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(mut x: Option<T>) -> u64 { let n = match x { Some(T { ref mut id }) => { *id += 1; *id } None => 0 }; x = None; n + u(x) }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(x: Option<T>) -> u64 { match x { Some(T { ref id }) if *id > 0 => *id, t => u(t) } }",
        // The pattern does not start a statement, or there is no statement to insert code before.
        "fn f(x: Option<T>) -> u64 { 1 + match x { Some(T { id }) => id, None => 0 } }",
        "fn f(x: Option<T>) -> u64 { let mut n = 0; while match x { Some(T { id }) => id > 0, None => false } { n += 1; break; } n }",
        "const X: Option<T> = None;\nconst M: u64 = match X { Some(T { id }) => id, None => 0 };\nfn f() -> u64 { M }",
        "fn f(x: Option<T>) -> u64 { let g = || match x { Some(T { id }) => id, None => 0 }; g() }",
        // Each loop iteration has its own value, or there is only one iteration.
        "fn f(x: Option<T>) -> u64 { loop { match x { Some(T { id }) => return id, None => return 0 } } }",
        "fn f(x: Option<T>) -> u64 { loop { loop { match x { Some(T { id }) => return id, None => return 0 } } } }",
        "fn f(mut x: Option<T>) -> u64 { let mut n = 0; loop { match x { Some(T { id }) => { n += id; x = if n < 3 { Some(T { id: n + 1 }) } else { None }; } None => break } } n }",
        "fn f(mut x: Option<T>) -> u64 { let mut n = 0; while let Some(T { id }) = x && id > 3 { n += id; x = None; } n }",
        "fn f(x: Result<T, T>) -> u64 { match x { Ok(T { id }) | Err(T { id }) => id } }",
        // Patterns that the lowering leaves unchanged.
        "fn f(x: Result<T, u64>) -> u64 { match x { Ok(T { id }) | Err(id) => id } }",
        "fn f(x: Option<T>) -> u64 { match x { Some(whole @ T { id }) => id + eat(whole), None => 0 } }",
        "fn f(x: Option<&T>) -> u64 { match x { Some(&T { id }) => id, None => 0 } }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(x: Option<T>) -> u64 { let n = match &x { Some(T { id }) => *id, None => 0 }; n + u(x) }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(mut x: Option<T>) -> u64 { if let Some(T { id }) = &mut x { *id += 1; } u(x) }",
        "fn f(m: std::rc::Rc<Option<T>>) -> u64 { match *m { Some(T { id }) => id, None => 0 } }",
        "pub enum E { A(T) }\nimpl Drop for E { fn drop(&mut self) {} }\nfn f(e: E) -> u64 { match e { E::A(T { id }) => id } }",
        "fn f(m: std::rc::Rc<T>) -> u64 { let T { id } = *m; id }",
        "static S: Option<T> = None;\nfn f() -> u64 { match S { Some(T { id }) => id, None => 0 } }",
        "static S: T = T { id: 1 };\nfn f() -> u64 { let T { id } = S; id }",
        "fn f(mut x: Option<T>) -> u64 { match x { Some(T { ref mut id }) => { *id += 1; *id } None => 0 } }",
        "#[linear]\npub struct S { id: u64, name: &'static str }\nfn f(x: Option<S>) -> u64 { match x { Some(S { id, name: \"a\nb\" }) => id, Some(S { id, .. }) => id, None => 0 } }",
        "#[linear]\npub struct S { by: std::borrow::Cow<'static, str> }\nfn f(x: Option<S>) -> usize { match x { Some(S { by: std::borrow::Cow::Borrowed(by) }) => by.len(), Some(S { .. }) => 0, None => 0 } }",
        // Refutable subpatterns beside a binding, and around one.
        "#[linear]\npub struct S { id: u64, name: String }\nfn f(x: Option<S>) -> usize { match x { Some(S { id: 0, name }) => name.len(), Some(S { name, .. }) => name.len(), None => 0 } }",
        "pub enum K { A(u64), B(u64) }\n#[linear]\npub struct S { k: K }\nfn f(x: Option<S>) -> u64 { match x { Some(S { k: K::A(n) }) => n, Some(S { k: K::B(n) }) => n, None => 0 } }",
        "pub enum K { A(u64), B(u64) }\n#[linear]\npub struct S { k: K }\nfn f(x: Option<S>) -> u64 { match x { Some(S { k: K::A(n) | K::B(n) }) => n, None => 0 } }",
        "pub enum K { A(u64) }\n#[linear]\npub struct S { k: K }\nfn f(x: Option<S>) -> u64 { match x { Some(S { k: K::A(n) }) => n, None => 0 } }",
        "#[linear]\npub struct S { k: Option<u64> }\nfn f(x: Option<S>) -> u64 { match x { Some(S { k: Some(n) }) => n, Some(S { k: None }) => 0, None => 0 } }",
        // The other variant is uninhabited.
        "#[linear]\npub struct S { k: Result<u64, std::convert::Infallible> }\nfn f(x: Option<S>) -> u64 { match x { Some(S { k: Ok(n) }) => n, None => 0 } }",
        "pub enum Never {}\npub enum K<X> { A(u64), B(X, u64) }\n#[linear]\npub struct S { k: K<(u64, Never)> }\nfn f(x: Option<S>) -> u64 { match x { Some(S { k: K::A(n) }) => n, None => 0 } }",
        // The place may be behind a reference: rsfx does not know its type.
        "pub struct W { t: Option<T> }\nfn same<X>(x: X) -> X { x }\nfn f(s: &W) -> u64 { let s = same(s); match s.t { Some(T { id }) => id, None => 0 } }",
        "pub struct W { t: Option<T> }\nfn f(c: &'static std::sync::OnceLock<W>) -> u64 { let Some(s) = c.get() else { return 0 }; match s.t { Some(T { id }) => id, None => 0 } }",
        "pub struct W { t: Option<T> }\ntrait Has { type X; fn has(&self) -> &Self::X; }\nfn f<B: Has<X = W>>(b: &B) -> u64 { let s = b.has(); match s.t { Some(T { id }) => id, None => 0 } }",
        "pub struct W { t: Option<T> }\nfn f<D: std::ops::Deref<Target = W>>(s: D) -> u64 { match s.t { Some(T { id }) => id, None => 0 } }",
        "pub struct W { t: Option<T> }\nfn f(s: impl std::ops::Deref<Target = W>) -> u64 { match s.t { Some(T { id }) => id, None => 0 } }",
        "fn f() { struct I { t: Option<T> } impl I { fn g(&self) -> u64 { match self.t { Some(T { id }) => id, None => 0 } } } }",
        // A capitalized name that is a binding.
        "#[linear]\npub struct S { name: String }\n#[allow(non_snake_case)]\nfn f(x: Option<S>) -> usize { match x { Some(S { name: X }) => X.len(), None => 0 } }",
        // One struct with two type arguments.
        "#[linear]\npub struct S<X> { x: X }\nfn f(r: Result<S<u8>, S<u16>>) -> u64 { match r { Ok(S { .. }) | Err(S { .. }) => 1 } }",
        // A reference that escapes an inner block, a loop, or a match arm without a block.
        "fn f(x: (T, u64)) -> u64 { let r = { let (T { ref id }, _) = x; id }; *r }",
        "fn f(x: Option<T>) -> u64 { let r = { let Some(T { ref id }) = x else { return 0 }; id }; *r }",
        "fn f(x: Option<T>) -> u64 { let r = loop { match x { Some(T { ref id }) => break id, None => return 0 } }; *r }",
        "fn f(o: Option<(Option<T>, u64)>) -> u64 { match o { Some((x, k)) => k + *match x { Some(T { ref id }) => id, None => &0 }, None => 0 } }",
        "fn f(o: Option<(Option<T>, u64)>) -> u64 { match o { Some((x, k)) => k + *{ match x { Some(T { ref id }) => id, None => &0 } }, None => 0 } }",
        "fn f() { fn g(x: Option<T>) -> u64 { let r = { match x { Some(T { ref id }) => id, None => &0 } }; *r } }",
    ]
    .iter()
    .enumerate()
    {
        let program = format!("#![deny(warnings)]\n#![allow(dead_code)]\n{CONSUME_PRELUDE}{code}\nfn main() {{}}\n");
        let output = run_rsfx("check", &format!("once-{at}"), &program);
        assert_eq!(output, "OK\n", "{code}");
    }
}

/// The prelude of the programs that use a value again. Their code starts on line 10.
const REUSE_PRELUDE: &str = "#[linear]\npub struct T { id: u64 }\n#[linear]\npub struct S { id: u64, name: String }\n#[linear]\npub struct D { id: u64 }\nimpl Drop for D { fn drop(&mut self) {} }\nfn eat(t: T) -> u64 { let T { id } = t; id }\nfn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\n";

/// Rust moves nothing here, and no move can be emitted, so rsfx reports the second use itself.
#[test]
fn a_use_after_a_non_moving_destructure_is_rejected() {
    for (at, (code, start)) in [
        (
            "fn f(x: Option<T>) -> u64 {\n    let mut n = 0;\n    while let Some(T { id }) = x {\n        n += id;\n        if n > 9 { break; }\n    }\n    n\n}",
            "main.rsfx:12: linear value `x` in function `f` is used again in the next round of the loop, but the pattern on line 12 destructured it",
        ),
        (
            "fn f(x: Option<T>) -> u64 {\n    let mut n = 0;\n    while let Some(T { id }) = x { n = id; break; }\n    n + u(x)\n}",
            "main.rsfx:13: linear value `x` in function `f` is used again, but the pattern on line 12 destructured it",
        ),
        // A guard, a `ref mut`, an or-pattern, and an `enum` with a `Drop`.
        (
            "fn f(x: Option<T>, k: u64) -> u64 { let n = match k { 0 if (if let Some(T { id }) = x { id > 0 } else { false }) => 1, _ => 2 }; n + u(x) }",
            "main.rsfx:10: ",
        ),
        (
            "fn f(mut x: Option<T>) -> u64 { let n = match x { Some(T { ref mut id }) => { *id += 1; *id } None => 0 }; n + u(x) }",
            "main.rsfx:10: ",
        ),
        (
            "fn w(x: Result<T, D>) -> u64 { match x { Ok(t) => eat(t), Err(d) => { let D { .. } = d; 0 } } } fn f(x: Result<T, D>) -> u64 { let n = match x { Ok(T { id }) | Err(D { id }) => id }; n + w(x) }",
            "main.rsfx:10: ",
        ),
        (
            "pub enum E { A(T), B } impl Drop for E { fn drop(&mut self) {} } fn f(e: E) -> (u64, E) { let n = match e { E::A(T { id }) => id, E::B => 0 }; (n, e) }",
            "main.rsfx:10: ",
        ),
        // A loop and a closure, where the struct has a `Drop` or a binding is a `ref`.
        (
            "fn f(x: Option<D>) -> u64 { let mut n = 0; loop { match x { Some(D { id }) => n += id, None => return n } if n > 9 { return n; } } }",
            "main.rsfx:10: ",
        ),
        (
            "fn f(x: Option<D>) -> (u64, Option<D>) { let g = || match x { Some(D { id }) => id, None => 0 }; (g(), x) }",
            "main.rsfx:10: ",
        ),
        (
            "fn f(x: Option<T>) -> u64 { let mut n = 0; loop { match x { Some(T { ref id }) => n += *id, None => return n } if n > 9 { return n; } } }",
            "main.rsfx:10: ",
        ),
        (
            "fn f(x: Option<S>) -> u64 { let mut n = 0; loop { loop { match x { Some(S { id, .. }) => n += id, None => return n } if n > 9 { break; } } if n > 99 { return n; } } }",
            "main.rsfx:10: ",
        ),
        // Values that a guard borrows.
        (
            "fn f(x: Option<T>) -> u64 { let n = match x { Some(T { ref id }) if *id > 3 => *id, _ => 0 }; n + u(x) }",
            "main.rsfx:10: ",
        ),
        (
            "#[linear] pub struct V { by: other::By } fn f(x: Option<V>) -> (u64, Option<V>) { let n = match x { Some(V { by }) if by.ok() => 1, _ => 0 }; (n, x) }",
            "main.rsfx:10: ",
        ),
        (
            "fn f(t: Option<T>) -> u64 { match t { Some(_) if (if let Some(T { id }) = t { id > 1 } else { false }) => 1, _ => u(t) } }",
            "main.rsfx:10: ",
        ),
        // A `return` in a closure or an `async` block exits only that closure or block.
        (
            "fn f(x: Option<S>) -> (u64, Option<S>) { let g = || { if let Some(S { id, .. }) = x { return id; } 0 }; let n = g(); (n, x) }",
            "main.rsfx:10: ",
        ),
        (
            "fn f(x: Option<S>) -> (u64, Option<S>) { let g = async { if let Some(S { id, .. }) = x { return id; } 0 }; (0, x) }",
            "main.rsfx:10: ",
        ),
        // Kinds of use.
        (
            "fn f(x: Option<T>) -> u64 { let mut n = 0; while let Some(T { id }) = x { n = id; break; } if let Some(_) = x { n += 1; } n }",
            "main.rsfx:10: ",
        ),
        (
            "fn f(mut p: (T, u64)) -> u64 { let mut n = 0; while let (T { id }, _) = p { n = id; break; } p.0.id = 1; n + p.1 }",
            "main.rsfx:10: ",
        ),
        (
            "fn f(a: [T; 2]) -> u64 { let mut n = 0; while let [T { id: 0 }, T { id }] = a { n = id; break; } n + a[1].id }",
            "main.rsfx:10: ",
        ),
        (
            "fn f(x: Option<T>) -> u64 with { Console } { let mut n = 0; while let Some(T { id }) = x { n = id; break; } println!(\"{x:?}\"); n }",
            "main.rsfx:10: ",
        ),
        (
            "pub struct A; pub trait Run { fn run(&self, t: Option<T>) -> u64; } impl Run for A { fn run(&self, t: Option<T>) -> u64 { let mut n = 0; while let Some(T { id }) = t { n += id; if n > 9 { break; } } n } }",
            "main.rsfx:10: ",
        ),
        (
            "fn f(x: Option<T>) -> u64 { let mut n = 0; while let Some(T { id }) = x { n = id; break; } if matches!(x, Some(_)) { n += 1; } n }",
            "main.rsfx:10: ",
        ),
        (
            "fn f(x: Option<T>) -> u64 { let mut n = 0; while let Some(T { id }) = x { n = id; break; } assert!(n > 0, \"{x:?}\"); n }",
            "main.rsfx:10: ",
        ),
        (
            "fn f(x: Option<T>) -> u64 { let mut n = 0; while let Some(T { id }) = x { n = id; break; } assert_eq!(n, 1, \"{x:?}\"); n }",
            "main.rsfx:10: ",
        ),
        (
            "fn f(x: Option<T>) -> u64 with { Console } { let mut n = 0; while let Some(T { id }) = x { n = id; break; } println!(\"{}\", format_args!(\"{x:?}\")); n }",
            "main.rsfx:10: ",
        ),
        (
            "pub struct W { t: Option<T>, k: u64 } fn f(w: W) -> (u64, W) { let mut n = 0; while let W { t: Some(T { id }), .. } = w { n = id; break; } (n, W { k: 1, ..w }) }",
            "main.rsfx:10: ",
        ),
        (
            "fn f(mut p: (T, u64)) -> u64 { let mut n = 0; while let (T { id }, _) = p { n = id; break; } (p.0.id, n) = (1, n + 1); n + p.1 }",
            "main.rsfx:10: ",
        ),
        // After a `let`, with and without an `else`.
        (
            "fn f(mut p: (T, u64)) -> u64 { let (T { ref mut id }, _) = p; *id += 1; let k = *id; k + eat(p.0) }",
            "main.rsfx:10: linear value `p` in function `f` is used again, but the pattern on line 10 destructured it",
        ),
        (
            "fn f(mut x: Option<T>) -> u64 { let Some(T { ref mut id }) = x else { return 0; }; *id += 1; let k = *id; k + u(x) }",
            "main.rsfx:10: linear value `x` in function `f` is used again, but the pattern on line 10 destructured it",
        ),
        // A destructuring assignment destructures it, also when a place in the pattern is not a
        // name.
        (
            "fn f(t: T) -> u64 { let n; T { id: n } = t; n + eat(t) }",
            "main.rsfx:10: linear value `t` in function `f` is used again, but the pattern on line 10 destructured it",
        ),
        (
            "fn f(p: (T, u64)) -> u64 { let mut a = (0, 0); (T { id: a.0 }, a.1) = p; a.0 + a.1 + eat(p.0) }",
            "main.rsfx:10: linear value `p` in function `f` is used again, but the pattern on line 10 destructured it",
        ),
        (
            "fn f(t: T) -> u64 { let mut n; let mut s = 0; loop { T { id: n } = t; s += n; if s > 9 { return s; } } }",
            "main.rsfx:10: linear value `t` in function `f` is used again in the next round of the loop, but the pattern on line 10 destructured it",
        ),
        // A match guard destructured it: any use in a later arm, or in the same arm, is reported.
        (
            "fn f(t: Option<T>) -> u64 {\n    match t {\n        Some(_) if (if let Some(T { id }) = t { id > 5 } else { false }) => 1,\n        Some(T { id }) => id,\n        None => 0,\n    }\n}",
            "main.rsfx:13: linear value `t` in function `f` is used again, but the pattern on line 12 destructured it",
        ),
        (
            "fn f(t: Option<T>) -> u64 { match t { Some(_) if (if let Some(T { id }) = t { id > 5 } else { false }) => 1, Some(t) => eat(t), None => 0 } }",
            "main.rsfx:10: linear value `t` in function `f` is used again, but the pattern on line 10 destructured it",
        ),
        (
            "fn f(t: Option<T>) -> u64 { match t { Some(_) if (if let Some(T { id }) = t { id > 5 } else { false }) => 1, Some(T { ref id }) => *id, None => 0 } }",
            "main.rsfx:10: linear value `t` in function `f` is used again, but the pattern on line 10 destructured it",
        ),
        (
            "fn f(t: Option<T>) -> u64 { match t { Some(_) if let Some(T { id }) = t && id > 5 => id, t => u(t) } }",
            "main.rsfx:10: linear value `t` in function `f` is used again, but the pattern on line 10 destructured it",
        ),
        (
            "fn f(t: Option<T>) -> u64 { match t { Some(T { id }) if (if let Some(T { id: k }) = t { k > 5 } else { false }) => id, _ => 0 } }",
            "main.rsfx:10: linear value `t` in function `f` is used again, but the pattern on line 10 destructured it",
        ),
        // A closure or an `async` block that assigns a new value may never run.
        (
            "fn f(mut x: Option<T>, k: u64) -> u64 { let mut n = 0; while let Some(T { id }) = x { n = id; break; } { let mut g = || { x = None; }; if k > 9 { g(); } } n + u(x) }",
            "main.rsfx:10: linear value `x` in function `f` is used again, but the pattern on line 10 destructured it",
        ),
        (
            "fn f(mut x: Option<T>) -> u64 { let mut n = 0; while let Some(T { id }) = x { n = id; break; } { let g = async { x = None; }; } n + u(x) }",
            "main.rsfx:10: linear value `x` in function `f` is used again, but the pattern on line 10 destructured it",
        ),
        // A loop assigns it a new value, but only after the first use.
        (
            "fn next(n: u64) -> Option<T> { if n > 0 { Some(T { id: n }) } else { None } } fn f(mut x: Option<T>) -> u64 { let mut n = 0; while let Some(T { id }) = x { n = id; break; } loop { n += u(x); if n > 9 { return n; } x = next(n); } }",
            "main.rsfx:10: linear value `x` in function `f` is used again, but the pattern on line 10 destructured it",
        ),
    ]
    .iter()
    .enumerate()
    {
        let program = format!("{REUSE_PRELUDE}{code}\nfn main() {{}}\n");
        let output = run_rsfx("check", &format!("again-{at}"), &program);
        assert!(
            output.contains(&format!("error[E0206] {start}")),
            "{code}: {output}"
        );
        assert_eq!(output.matches("E0206").count(), 1, "{code}: {output}");
    }
}

/// These do not use a value a second time: a use of another part, of a newly assigned value, and a
/// borrow.
#[test]
fn parts_that_were_not_destructured_may_be_used() {
    for (at, code) in [
        // Another part, and no part at all.
        "#[allow(irrefutable_let_patterns)]\nfn f(p: (T, u64)) -> u64 { let mut n = 0; while let (T { id }, _) = p { n += id; break; } n + p.1 }",
        "#[allow(irrefutable_let_patterns)]\nfn f(p: (T, u64)) -> u64 { let mut n = 0; while let (T { id }, _) = p { n += id; break; } if matches!(p, (_, 3)) { n += 1; } n }",
        "#[allow(irrefutable_let_patterns)]\nfn f(p: (T, u64)) -> u64 { let mut n = 0; while let (T { id }, _) = p { n += id; break; } let _ = p; n }",
        "fn f(t: Option<T>) -> u64 with { Console } { let mut n = 0; while let Some(T { id }) = t { n += id; break; } println!(\"{t}\", t = n); n }",
        "fn f(t: Option<T>) -> u64 with { Console } { let mut n = 0; while let Some(T { id }) = t { n += id; break; } println!(\"{} {}\", n, \"{t}\"); n }",
        "pub enum E { A(T) }\n#[allow(irrefutable_let_patterns, unreachable_patterns)]\nfn f(e: E) -> u64 { let mut n = 0; while let E::A(T { id }) = e { n += id; break; } if matches!(e, E::A(_)) { n += 1; } n }",
        // A newly assigned value.
        "#[allow(irrefutable_let_patterns)]\nfn f(mut p: (T, u64)) -> (u64, (T, u64)) { let mut n = 0; while let (T { id }, _) = p { n += id; break; } p.0 = T { id: 1 }; (n, p) }",
        "fn f(mut x: Option<T>) -> (u64, Option<T>) { let mut n = 0; while let Some(T { id }) = x { n += id; break; } x = None; (n, x) }",
        "fn f(mut x: Option<T>) -> u64 { let mut n = 0; while let Some(T { id }) = x { n += id; x = if n < 3 { Some(T { id: n + 1 }) } else { None }; } n }",
        // A new value for each place of a destructuring assignment.
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(mut x: Option<T>) -> u64 { let mut n = 0; while let Some(T { id }) = x { n += id; break; } (x, n) = (None, n + 1); n + u(x) }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(mut x: Option<T>) -> u64 { let mut n = 0; while let Some(T { id }) = x { n += id; break; } (x, _) = (None, 1); n + u(x) }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(mut x: Option<T>) -> u64 { let mut n = 0; while let Some(T { id }) = x { n += id; break; } (.., x) = (1, 2, None); n + u(x) }",
        "fn next(n: u64) -> Option<T> { if n < 9 { Some(T { id: n + 1 }) } else { None } }\nfn f(mut x: Option<T>) -> u64 { let mut n = 0; while let Some(T { id }) = x { (n, x) = (n + id, next(n)); } n }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(mut x: Option<T>, mut y: Option<T>) -> u64 { let mut n = u(y); while let Some(T { id }) = x { n += id; break; } [x, y] = [None, None]; n + u(x) + u(y) }",
        "pub struct P { a: Option<T>, b: u64 }\nfn mk() -> P { P { a: None, b: 1 } }\nfn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(mut x: Option<T>) -> u64 { let mut n = 0; let k; while let Some(T { id }) = x { n += id; break; } P { a: x, b: k } = mk(); n + k + u(x) }",
        "pub struct P(Option<T>, u64);\nfn mk() -> P { P(None, 1) }\nfn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(mut x: Option<T>) -> u64 { let mut n = 0; let k; while let Some(T { id }) = x { n += id; break; } P(x, k) = mk(); n + k + u(x) }",
        // Values that an assignment does not destructure, and ones that it destructures once.
        "fn f(t: T) -> u64 { let n; T { id: n } = t; n }",
        "fn f(p: (T, u64)) -> u64 { let n; (T { id: n }, _) = p; n + p.1 }",
        "#[allow(irrefutable_let_patterns)]\nfn f(p: (T, u64)) -> u64 { let mut n = 0; while let (T { id }, _) = p { n += id; break; } let k; (.., k) = p; n + k }",
        // The other fields of a struct that only contains a linear one.
        "pub struct W { t: Option<T>, k: u64 }\nfn uw(w: W) -> u64 { let W { t, k } = w; t.map_or(k, eat) }\nfn f(w: W) -> u64 { while let W { t: Some(T { id }), .. } = w { return id + w.k; } uw(w) }",
        "#[linear]\npub struct S { id: u64, name: String }\npub struct W { s: Option<S>, k: u64 }\nfn us(s: Option<S>) -> u64 { s.map_or(0, |s| { let S { id, name } = s; id + name.len() as u64 }) }\nfn uw(w: W) -> u64 { let W { s, k } = w; us(s) + k }\nfn f(w: W) -> u64 { loop { if let W { s: Some(S { id, .. }), .. } = w { return uw(W { s: None, ..w }) + id; } else { return uw(w); } } }",
        "pub struct K { t: T, b: u64 }\nfn uk(k: K) -> u64 { let K { t, b } = k; eat(t) + b }\nfn f(mut k: K) -> u64 { let mut n = 0; while let K { t: T { id }, b: 0..=9 } = k { n += id; k.t = T { id: 1 }; k.b += 5; } n + uk(k) }",
        // Used once, and on the control-flow paths where the pattern did not match.
        "fn f(x: Option<T>) -> u64 { let mut n = 0; while let Some(T { id }) = x { n += id; break; } n }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(mut x: Option<T>) -> u64 { match x { Some(T { ref mut id }) => { *id += 1; *id } _ => u(x) } }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(x: Option<T>) -> u64 { match x { Some(T { ref id }) if *id > 3 => *id, _ => u(x) } }",
        // A match guard borrows the value before the pattern of its arm moves it.
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(t: Option<T>) -> u64 { match t { Some(T { ref id }) if t.is_some() && *id > 3 => *id, _ => u(t) } }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(t: Option<T>) -> u64 { match t { Some(T { ref id }) if matches!(t, Some(T { id: 3 })) => *id, _ => u(t) } }",
        "#[linear]\npub struct S { id: u64, name: String }\nfn us(s: Option<S>) -> u64 { s.map_or(0, |s| { let S { id, name } = s; id + name.len() as u64 }) }\nfn f(t: Option<S>) -> u64 { match t { Some(S { id, ref name }) if t.is_some() && !name.is_empty() => id, _ => us(t) } }",
        "pub enum E { A(T), B }\nimpl E { fn ok(&self) -> bool { true } }\nimpl Drop for E { fn drop(&mut self) {} }\nfn f(e: E) -> (u64, Option<E>) { match e { E::A(T { id }) if e.ok() => (id, None), _ => (0, Some(e)) } }",
        "#[linear]\npub struct D { id: u64 }\nfn w(x: Result<T, D>) -> u64 { match x { Ok(t) => eat(t), Err(d) => { let D { id } = d; id } } }\nfn f(x: Result<T, D>) -> u64 { match x { Ok(T { id }) | Err(D { id }) if x.is_ok() && id > 1 => id, _ => w(x) } }",
        "#[linear]\npub struct D { id: u64 }\nimpl Drop for D { fn drop(&mut self) {} }\nfn f(t: Option<D>) -> (u64, Option<D>) { loop { return match t { Some(D { id }) if t.is_some() && id > 1 => (id, None), _ => (0, t) }; } }",
        // The guard destructures it for an arm that binds nothing, and leaves it on the other path.
        "fn f(t: Option<T>) -> u64 { match t { Some(_) if let Some(T { id }) = t => id, Some(t) => eat(t), None => 0 } }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(t: Option<T>) -> u64 { match t { Some(_) if matches!(t, Some(T { id: 3 })) => u(t), Some(T { id }) => id, None => 0 } }",
        // A nested function has its own variables.
        "fn f(x: Option<T>) -> u64 { let mut n = 0; while let Some(T { id }) = x { n += id; break; } fn g(x: u64) -> u64 { x + 1 } g(n) }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(x: Option<T>) -> u64 { fn g(x: Option<T>) -> u64 { let mut n = 0; while let Some(T { id }) = x { n += id; break; } n } g(None) + u(x) }",
        "macro_rules! m { ($a:ident => $b:expr) => { $a + $b } }\nfn f(t: T) -> u64 { fn g(t: u64) -> u64 { m!(t => 1) } g(1) + eat(t) }",
        "#[effect]\npub trait Clock { fn now(&self) -> u64; }\nfn f(step: impl Fn() -> u64, t: T) -> u64 with { Clock } { fn g(step: fn() -> u64) -> u64 { step() } fn one() -> u64 { 1 } g(one) + step() + eat(t) }",
        // Only borrowed, then consumed once.
        "fn f(t: T) -> u64 { let three = matches!(t, T { id: 3 }); eat(t) + u64::from(three) }",
        "fn f(v: [T; 1]) -> u64 { let n = match v[0] { T { id } => id }; let [t] = v; eat(t) + n }",
        "pub struct W { t: Option<T> }\nfn f(w: W) -> (u64, W) { let mut n = 0; while let Some(T { id }) = w.t { n += id; break; } (n, w) }",
        "#[allow(irrefutable_let_patterns)]\nfn f(x: Option<T>) -> u64 { match x { Some(n) if let T { id } = n && id > 3 => eat(n), Some(n) => eat(n), None => 0 } }",
    ]
    .iter()
    .enumerate()
    {
        let program = format!("#![deny(warnings)]\n#![allow(dead_code)]\n{CONSUME_PRELUDE}{code}\nfn main() {{}}\n");
        let output = run_rsfx("check", &format!("looked-{at}"), &program);
        assert_eq!(output, "OK\n", "{code}");
    }
}

/// A use of another variable with the same name, an assignment of a new value, and a borrow alone
/// consume no value.
#[test]
fn a_borrow_does_not_consume_a_value() {
    for (at, code) in [
        "fn f(t: T) -> u64 { fn g(t: u64) -> u64 { t } g(1) }",
        "fn f(v: Vec<T>) -> u64 { fn g(v: Vec<u64>) -> u64 { assert!(v.is_empty()); 1 } g(Vec::new()) }",
        "fn f(v: Vec<T>) -> u64 { fn g(v: Vec<u64>) -> u64 { if v.len() > 0 { return 1; } 2 } g(Vec::new()) }",
        "fn f(mut t: Option<T>) -> u64 { let mut n = 0; (t, n) = (None, n + 1); n + t.map_or(0, eat) }",
        "fn f(t: T) -> bool { matches!(t, T { id: 3 }) }",
        "fn f(v: [T; 1]) -> u64 { match v[0] { T { id } => id } }",
    ]
    .iter()
    .enumerate()
    {
        let program = format!("{CONSUME_PRELUDE}{code}\nfn main() {{}}\n");
        let output = run_rsfx("check", &format!("look-{at}"), &program);
        assert!(output.contains("error[E0201]"), "{code}: {output}");
    }
}

/// The value is dropped at the end of the block, as if it had not been destructured.
#[test]
fn destructuring_does_not_drop_the_value_earlier() {
    let program = r#"use std::cell::Cell;
#[linear]
struct Locked<'a> { id: u64, held: &'a Cell<bool> }
impl Drop for Locked<'_> { fn drop(&mut self) { self.held.set(false); } }
fn by_let(l: Locked, held: &Cell<bool>) -> (u64, bool) { let Locked { id, .. } = l; (id, held.get()) }
fn by_match(l: Locked, held: &Cell<bool>) -> (u64, bool) { let id = match l { Locked { id, .. } => id }; (id, held.get()) }
fn with_bindings(l: Option<Locked>, held: &Cell<bool>) -> (u64, bool) { let id = match l { Some(Locked { id, .. }) => id, None => 0 }; (id, held.get()) }
fn without_any(l: Option<Locked>, held: &Cell<bool>) -> bool { match l { Some(Locked { .. }) => {} None => {} } held.get() }
fn with_a_guard(l: Option<Locked>, held: &Cell<bool>) -> (u64, bool) { let id = match l { Some(Locked { id, .. }) if id > 0 => id, Some(Locked { .. }) => 0, None => 0 }; (id, held.get()) }
fn in_a_chain(l: Option<Locked>, held: &Cell<bool>) -> (u64, bool) { let mut seen = 0; if let Some(Locked { id, .. }) = l && id > 0 { seen = id; } (seen, held.get()) }
fn in_a_while(l: Option<Locked>, held: &Cell<bool>) -> (u64, bool) { let mut sum = 0; while let Some(Locked { id, .. }) = l { sum += id; break; } (sum, held.get()) }
fn in_a_block(held: &Cell<bool>) -> (bool, bool) {
    let inside = { let l = Some(Locked { id: 6, held }); let _ = match l { Some(Locked { id, .. }) => id, None => 0 }; held.get() };
    (inside, held.get())
}
fn by_an_inner_let(l: (Locked, u64), held: &Cell<bool>) -> (u64, bool) { let n = { let (Locked { id, .. }, n) = l; id + n }; (n, held.get()) }
fn by_an_inner_let_else(l: Option<Locked>, held: &Cell<bool>) -> (u64, bool) { let n = { let Some(Locked { id, .. }) = l else { return (0, true) }; id }; (n, held.get()) }
fn in_a_loop(l: Option<Locked>, held: &Cell<bool>) -> (u64, bool) { let n = loop { match l { Some(Locked { id, .. }) => break id, None => break 0 } }; (n, held.get()) }
fn main() with { Console } {
    let held = Cell::new(true);
    println!("{:?}", by_let(Locked { id: 1, held: &held }, &held));
    held.set(true);
    println!("{:?} {}", by_match(Locked { id: 2, held: &held }, &held), held.get());
    held.set(true);
    println!("{:?}", with_bindings(Some(Locked { id: 3, held: &held }), &held));
    held.set(true);
    println!("{}", without_any(Some(Locked { id: 0, held: &held }), &held));
    held.set(true);
    println!("{:?}", with_a_guard(Some(Locked { id: 4, held: &held }), &held));
    held.set(true);
    println!("{:?}", in_a_chain(Some(Locked { id: 5, held: &held }), &held));
    held.set(true);
    println!("{:?}", in_a_block(&held));
    held.set(true);
    println!("{:?}", in_a_while(Some(Locked { id: 7, held: &held }), &held));
    held.set(true);
    println!("{:?}", by_an_inner_let((Locked { id: 8, held: &held }, 1), &held));
    held.set(true);
    println!("{:?}", by_an_inner_let_else(Some(Locked { id: 10, held: &held }), &held));
    held.set(true);
    println!("{:?}", in_a_loop(Some(Locked { id: 11, held: &held }), &held));
}
"#;
    assert_eq!(
        run_rsfx("run", "drop", program),
        "(1, true)\n(2, true) false\n(3, true)\ntrue\n(4, true)\n(5, true)\n(true, false)\n(7, true)\n(9, true)\n(10, true)\n(11, true)\n"
    );
}

#[test]
fn a_destructured_value_is_moved_in_the_emitted_rust() {
    let program = "#[linear]\nstruct T { id: u64 }\nstruct P { id: u64 }\nfn f(t: T, p: P) -> u64 {\n    let T { id } = t;\n    let P { id: n } = p;\n    id + n\n}\n";
    insta::assert_snapshot!(run_rsfx("emit-rust", "emitted", program), @r"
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

/// The variable that holds the value is declared only in the configurations that have the
/// statement.
#[test]
fn an_inserted_declaration_follows_the_cfg_of_its_statement() {
    let program = r#"
#[linear]
pub struct T { id: u64 }
fn by_let(t: T) -> u64 {
    #[cfg(windows)]
    let T { id } = t;
    #[cfg(not(windows))]
    let T { id } = t;
    id
}
fn by_match(t: Option<T>) -> u64 {
    #[cfg(windows)]
    let n = match t { Some(T { id }) => id + 1, None => 0 };
    #[cfg(not(windows))]
    let n = match t { Some(T { id }) => id, None => 0 };
    n
}
fn main() with { Console } {
    println!("{} {}", by_let(T { id: 3 }), by_match(Some(T { id: 4 })));
}
"#;
    let n = if cfg!(windows) { 5 } else { 4 };
    let output = run_rsfx("run", "in-front", program);
    assert!(output.ends_with(&format!("3 {n}\n")), "{output}");
}

/// For a nested pattern, only the path on which it matched moves the value.
#[test]
fn a_nested_destructure_moves_the_value_only_when_it_matches() {
    let program = r#"#[linear]
struct T { id: u64 }
fn arm(t: Option<T>) -> u64 {
    let n = match t { Some(T { id }) => id, None => 0 };
    n
}
fn last(t: Option<T>) -> u64 {
    if let Some(T { id }) = t { return id; }
    0
}
fn chain(t: Option<T>) -> u64 {
    if let Some(T { id }) = t && id > 3 { return id; }
    0
}
fn pair(t: (T, u64)) -> u64 {
    let (T { id }, n) = t;
    id + n
}
fn other(t: Option<T>) -> u64 {
    let Some(T { id }) = t else { return 0 };
    id
}
fn closure(t: Option<T>) -> u64 {
    let g = || match t { Some(T { id }) => id, None => 0 };
    g()
}
"#;
    insta::assert_snapshot!(run_rsfx("emit-rust", "received", program), @r"
    // Generated by rsfx compiler
    #![allow(non_snake_case, clippy::blocks_in_conditions, clippy::borrow_deref_ref)]
    struct T { id: u64 }

    fn arm(t: Option<T>) -> u64 {
        let __rsfx_held29; let n = match t { Some(__rsfx_taken29 @ T { id: _ }) => { __rsfx_held29 = __rsfx_taken29; let T { id } = __rsfx_held29; id }, None => 0 };
        n
    }

    fn last(t: Option<T>) -> u64 {
        let __rsfx_held18; if let Some(__rsfx_taken18 @ T { id: _ }) = t { __rsfx_held18 = __rsfx_taken18; let T { id } = __rsfx_held18; return id; }
        0
    }

    fn chain(t: Option<T>) -> u64 {
        let __rsfx_held18; if let Some(__rsfx_taken18 @ T { id: _ }) = t && { __rsfx_held18 = __rsfx_taken18; true } && let T { id } = __rsfx_held18 && id > 3 { return id; }
        0
    }

    fn pair(t: (T, u64)) -> u64 {
        let (__rsfx_taken11 @ T { id: _ }, n) = t; let T { id } = __rsfx_taken11;
        id + n
    }

    fn other(t: Option<T>) -> u64 {
        let Some(__rsfx_taken15 @ T { id: _ }) = t else { return 0 }; let T { id } = __rsfx_taken15;
        id
    }

    fn closure(t: Option<T>) -> u64 {
        let g = || match t { Some(__rsfx_taken32 @ T { id: _ }) => { let T { id } = __rsfx_taken32; id }, None => 0 };
        g()
    }
    ");
}

/// For a `let` in an inner block, the variable that holds the value is declared in front of the
/// block.
#[test]
fn an_inner_let_declares_the_holding_variable_before_its_block() {
    let program = "#[linear]\nstruct T { id: u64 }\nfn f(t: (T, u64)) -> u64 {\n    let n = { let (T { id }, n) = t; id + n };\n    n\n}\n";
    let output = run_rsfx("emit-rust", "inner-let", program);
    let line = "    let __rsfx_held21; let n = { let (__rsfx_taken21 @ T { id: _ }, n) = t; __rsfx_held21 = __rsfx_taken21; let T { id } = __rsfx_held21; id + n };";
    assert!(output.contains(line), "{output}");
}

/// The pattern has already matched: the second pattern does not test subpatterns that bind nothing,
/// and has an `else` only where rustc requires one.
#[test]
fn the_second_pattern_is_irrefutable_where_possible() {
    let program = "#[linear]\nstruct S { id: u64, k: K }\nenum K { A(u64), B }\nfn f(x: Option<S>) -> u64 {\n    match x { Some(S { id: 0, k: K::A(n) }) => n, Some(S { .. }) => 0, None => 0 }\n}\nfn g(x: Option<S>) -> bool {\n    match x { Some(S { id: 0, k }) => matches!(k, K::B), Some(S { .. }) => false, None => false }\n}\n";
    let output = run_rsfx("emit-rust", "again", program);
    for line in [
        "let S { id : _ , k : K :: A (n) } = __rsfx_held21 else { ::core::unreachable!() }; n }",
        "let S { id : _ , k } = __rsfx_held21; matches!(k, K::B) }",
    ] {
        assert!(output.contains(line), "{line}: {output}");
    }
    assert!(!output.contains("irrefutable_let_patterns"), "{output}");
}

/// A `ref mut` needs a variable that is `mut`, as in Rust.
#[test]
fn a_ref_mut_binding_requires_a_mut_variable() {
    let program = "#[linear]\nstruct T { id: u64 }\nfn f(x: Option<T>) -> u64 {\n    match x { Some(T { ref mut id }) => { *id += 1; *id } None => 0 }\n}\nfn main() {}\n";
    let output = run_rsfx("check", "lent", program);
    assert!(output.contains("error[E0596] main.rsfx:4"), "{output}");
}

#[test]
fn a_multiline_literal_preserves_line_numbers() {
    let program = "#[linear]\nstruct S { id: u64, name: &'static str }\nfn f(x: Option<S>) -> u64 { match x { Some(S { id, name: \"a\nb\" }) => id, Some(S { id, .. }) => id, None => 0 } }\nfn g() -> u64 { \"x\" }\nfn main() {}\n";
    let output = run_rsfx("check", "lines", program);
    assert!(output.contains("error[E0308] main.rsfx:5"), "{output}");
}

/// Two steps that another step must follow, expressed as proofs.
const STEPS: &str = include_str!("../examples/proof_pipeline.rsfx");

#[test]
fn a_ghost_is_a_proof_that_is_consumed_once() {
    assert_eq!(run_rsfx("check", "steps", STEPS), "OK\n");
    let run_output = run_rsfx("run", "steps-run", STEPS);
    assert!(
        run_output.starts_with("warning: 1 line(s) without a value\n"),
        "{run_output}"
    );
    let rust = run_rsfx("emit-rust", "steps-emitted", STEPS);
    assert!(
        !rust.contains("ghost)") && rust.contains("pub struct Checked(());"),
        "{rust}"
    );

    let not_consumed = STEPS.replace("    flush(warnings, found);\n", "");
    let output = run_rsfx("check", "steps-lost", &not_consumed);
    assert!(
        output.contains("error[E0201]") && output.contains("`found: Unreported`"),
        "{output}"
    );

    let consumed_twice = STEPS.replace(
        "    flush(warnings, found);\n",
        "    flush(warnings, found);\n    flush(warnings, found);\n",
    );
    let output = run_rsfx("check", "steps-twice", &consumed_twice);
    assert!(output.starts_with("error[E0382]"), "{output}");
}

#[test]
fn an_or_error_ghost_may_be_dropped_on_an_error_return() {
    let code = |attribute: &str| {
        format!(
            "{attribute}\nstruct P;\nfn read(n: u64) -> Result<u64, u64> {{ if n > 1 {{ Err(n) }} else {{ Ok(n) }} }}\nfn f(p: P, n: u64) -> Result<u64, u64> {{ let n = read(n)?; let P = p; Ok(n) }}\nfn main() {{}}\n"
        )
    };
    let output = run_rsfx("check", "error-kept", &code("#[linear(ghost)]"));
    assert!(output.starts_with("error[E0201] main.rsfx:4: "), "{output}");
    let output = run_rsfx(
        "check",
        "error-dropped",
        &code("#[linear(ghost, or_error)]"),
    );
    assert_eq!(output, "OK\n");
}

#[test]
fn a_ghost_must_be_zero_sized() {
    let start = "use std::marker::PhantomData;\nuse std::marker::PhantomData as Of;\n#[linear(ghost)]\npub struct P;\n#[linear]\npub struct L;\npub struct E;\npub struct H { p: P }\ntype Alias = P;\ntype Lent = &'static P;\n";
    for (at, declaration) in [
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
        let program = format!("{start}#[linear(ghost)]\n{declaration}\nfn main() {{}}\n");
        let output = run_rsfx("check", &format!("nothing-{at}"), &program);
        assert_eq!(output, "OK\n", "{declaration}");
    }
    // Each case has the reported line, after the 10 lines of `start` and the attribute.
    for (at, (declaration, line, reason)) in [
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
        // None of these types is itself `#[linear(ghost)]`.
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
        let program = format!("{start}#[linear(ghost)]\n{declaration}\nfn main() {{}}\n");
        let output = run_rsfx("check", &format!("something-{at}"), &program);
        assert!(
            output.starts_with(&format!(
                "error[E0205] main.rsfx:{line}: ghost `G` {reason}"
            )),
            "{declaration}: {output}"
        );
    }
}

#[test]
fn a_ghost_constructible_outside_its_module_is_warned() {
    let program = |declaration: &str| {
        format!(
            "mod top {{\n#[linear(ghost)]\npub struct Q(());\npub mod a {{\nuse super::*;\n{declaration}\n}}\n}}\nfn main() {{}}\n"
        )
    };
    let private_field_help = "make one of its fields private";
    let unit_struct_help = "give it a private field (`struct G(());`)";
    for (at, (declaration, line, help)) in [
        ("#[linear(ghost)] pub struct G;", 6, unit_struct_help),
        ("#[linear(ghost)] pub struct G {}", 6, unit_struct_help),
        ("#[linear(ghost)] pub struct G();", 6, unit_struct_help),
        ("#[linear(ghost)] pub(crate) struct G;", 6, unit_struct_help),
        ("#[linear(ghost)] pub(super) struct G;", 6, unit_struct_help),
        (
            "#[linear(ghost)] pub(in crate::top) struct G;",
            6,
            unit_struct_help,
        ),
        (
            "#[linear(ghost)] #[non_exhaustive] pub struct G;",
            6,
            unit_struct_help,
        ),
        (
            "#[linear(ghost, or_error)] pub struct G;",
            6,
            unit_struct_help,
        ),
        (
            "#[linear(ghost)] pub struct G { pub n: () }",
            6,
            private_field_help,
        ),
        (
            "#[linear(ghost)] pub struct G(pub(crate) ());",
            6,
            private_field_help,
        ),
        (
            "#[linear(ghost)] pub struct G(pub (), pub(super) ());",
            6,
            private_field_help,
        ),
        (
            "#[linear(ghost)] pub struct G<T>(pub std::marker::PhantomData<T>);",
            6,
            private_field_help,
        ),
        // Holding a `Q` does not show that the step that `G` proves was taken.
        (
            "#[linear(ghost)] pub struct G { pub q: Q }",
            6,
            private_field_help,
        ),
        // Reported at the line of the struct, not of its attributes.
        (
            "#[linear(ghost)]\n#[must_use]\npub struct G;",
            8,
            unit_struct_help,
        ),
    ]
    .iter()
    .enumerate()
    {
        let output = run_rsfx("check", &format!("open-{at}"), &program(declaration));
        let expected = format!(
            "warning[W0407] main.rsfx:{line}: ghost `G` can be constructed outside of its module `top::a`, so a value of it proves nothing: {help}\nOK\n"
        );
        assert_eq!(output, expected, "{declaration}");
    }

    for (at, declaration) in [
        "#[linear(ghost)] pub struct G(());",
        "#[linear(ghost)] pub struct G { n: () }",
        "#[linear(ghost)] pub struct G(pub (), ());",
        "#[linear(ghost)] pub struct G(pub(self) ());",
        "#[linear(ghost)] pub struct G(pub(in crate::top::a) ());",
        "#[linear(ghost)] struct G;",
        "#[linear(ghost)] pub(self) struct G;",
        // A linear struct that is not a ghost may be meant to be constructed anywhere, and only
        // consumed.
        "#[linear] pub struct G { pub n: u64 }",
    ]
    .iter()
    .enumerate()
    {
        let output = run_rsfx("check", &format!("closed-{at}"), &program(declaration));
        assert_eq!(output, "OK\n", "{declaration}");
    }

    // Every module can access the private fields of a struct at the root.
    let root = "#[linear(ghost)]\npub struct G;\nfn main() {}\n";
    assert_eq!(run_rsfx("check", "open-root", root), "OK\n");

    // Neither diagnostic suppresses the other.
    let holds = program("#[linear(ghost)] pub struct G { pub n: u64 }");
    let output = run_rsfx("check", "open-holds", &holds);
    assert!(
        output.contains("error[E0205] main.rsfx:6: ")
            && output.contains("warning[W0407] main.rsfx:6: "),
        "{output}"
    );
}

/// If only some `#[cfg(..)]` configurations have the private field, the warning names the others.
#[test]
fn a_ghost_constructible_in_one_configuration_is_reported_for_it() {
    let program =
        "mod a {\n#[linear(ghost)]\npub struct G {\n#[cfg(unix)]\nn: (),\n}\n}\nfn main() {}\n";
    let output = run_rsfx("check", "open-way", program);
    assert!(
        output.starts_with("warning[W0407] main.rsfx:3: ")
            && output.contains("(where `not(unix)`)"),
        "{output}"
    );
}

/// A name alone does not identify a struct or a trait.
#[test]
fn a_ghost_is_distinguished_from_same_named_items() {
    let ghost = "mod a { #[linear(ghost)] pub struct Q(()); }\nmod b {\n    pub struct Q(pub u64);\n    #[linear(ghost)] pub struct X(pub Q);\n}\nfn main() {}\n";
    let output = run_rsfx("check", "own-ghost", ghost);
    assert!(
        output.contains("error[E0205] main.rsfx:4: ghost `X` holds `Q` in `0`"),
        "{output}"
    );

    let own = "mod m { pub struct PhantomData(pub u64); }\nuse m::PhantomData;\n#[linear(ghost)]\npub struct G(PhantomData);\nfn main() {}\n";
    let output = run_rsfx("check", "own-phantom", own);
    assert!(output.starts_with("error[E0205] main.rsfx:4: "), "{output}");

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
            "mod a { #[linear(ghost)] pub struct Q(()); }\nmod b { use super::a::Q as R; #[linear(ghost)] pub struct X { r: R, q: crate::a::Q } }\nfn main() {}\n",
        ),
        (
            "glob-ghost",
            "#[linear(ghost)]\npub struct G;\nmod m { use super::*; #[linear(ghost)] pub struct H(G); }\nfn main() {}\n",
        ),
    ] {
        assert_eq!(run_rsfx("check", name, program), "OK\n", "{name}");
    }
}

/// The program of one case below: `{G}` is the ghost, `{STD}` the `use` of the standard
/// `PhantomData`, and `{OWN}` a `PhantomData` of the program.
fn phantom_program(body: &str) -> String {
    let body = body
        .replace("{G}", "#[linear(ghost)] pub struct G<T>(PhantomData<T>);")
        .replace("{STD}", "use std::marker::PhantomData;")
        .replace("{OWN}", "pub struct PhantomData<T>(pub T);");
    format!("{body}\nfn main() {{}}\n")
}

#[test]
fn a_ghost_may_hold_the_standard_phantom_data_that_a_glob_imports() {
    for (name, body) in [
        ("issue", "mod p { {STD} pub mod s { use super::*; {G} } }"),
        (
            "named-super",
            "mod p { {STD} pub mod s { use super::PhantomData; {G} } }",
        ),
        (
            "pub-use-parent",
            "mod p { pub {STD} pub mod s { use super::*; {G} } }",
        ),
        (
            "sibling-pub-use",
            "mod a { pub {STD} } mod b { use crate::a::*; {G} }",
        ),
        (
            "core-path",
            "mod p { use core::marker::PhantomData; mod s { use super::*; {G} } }",
        ),
        ("root-use", "{STD} mod s { use super::*; {G} }"),
        ("crate-glob", "{STD} mod p { mod s { use crate::*; {G} } }"),
        (
            "two-levels",
            "mod q { {STD} mod p { use super::*; mod s { use super::*; {G} } } }",
        ),
        (
            "three-levels",
            "mod r { {STD} mod q { use super::*; mod p { use super::*; mod s { use super::*; {G} } } } }",
        ),
        ("std-glob-direct", "mod s { use std::marker::*; {G} }"),
        (
            "std-glob-parent",
            "mod p { use std::marker::*; mod s { use super::*; {G} } }",
        ),
        (
            "std-glob-two-levels",
            "mod q { use std::marker::*; mod p { use super::*; mod s { use super::*; {G} } } }",
        ),
        // The first candidate of the standard library need not be its `PhantomData`.
        (
            "other-std-glob-first",
            "mod p { {STD} mod s { use std::fmt::*; use super::*; {G} } }",
        ),
        (
            "two-std-globs",
            "mod s { use std::fmt::*; use std::marker::*; {G} }",
        ),
        (
            "renamed",
            "mod p { use std::marker::PhantomData as Of; mod s { use super::*; #[linear(ghost)] pub struct G<T>(Of<T>); } }",
        ),
        (
            "module-by-glob",
            "mod p { use std::marker; mod s { use super::*; #[linear(ghost)] pub struct G<T>(marker::PhantomData<T>); } }",
        ),
        (
            "std-star",
            "mod s { use std::*; #[linear(ghost)] pub struct G<T>(marker::PhantomData<T>); }",
        ),
        (
            "alias-in-parent",
            "mod p { type Of<T> = std::marker::PhantomData<T>; mod s { use super::*; #[linear(ghost)] pub struct G<T>(Of<T>); } }",
        ),
        (
            "alias-of-glob",
            "mod p { {STD} mod q { use super::*; pub type Of<T> = PhantomData<T>; } mod s { use super::q::*; #[linear(ghost)] pub struct G<T>(Of<T>); } }",
        ),
        // A glob does not import a type of the program that is not visible to it.
        (
            "own-private-elsewhere",
            "mod a { struct PhantomData<T>(T); } mod s { use crate::a::*; use std::marker::*; {G} }",
        ),
        (
            "own-private-elsewhere-named",
            "mod a { struct PhantomData<T>(T); } mod p { {STD} mod s { use crate::a::*; use super::*; {G} } }",
        ),
        (
            "glob-cannot-see-own",
            "mod q { struct PhantomData<T>(T); pub mod s { use crate::b::*; {G} } } mod b { pub use crate::q::*; pub use std::marker::*; }",
        ),
        (
            "glob-cannot-see-own-other-order",
            "mod q { struct PhantomData<T>(T); pub mod s { use crate::b::*; {G} } } mod b { pub use std::marker::*; pub use crate::q::*; }",
        ),
        (
            "own-ghost-by-glob-after-std",
            "mod p { #[linear(ghost)] pub struct D(()); mod s { use std::marker::*; use super::*; #[linear(ghost)] pub struct G(D); } }",
        ),
        (
            "own-function-same-name",
            "mod p { {STD} mod s { use super::*; #[allow(non_snake_case)] fn PhantomData() {} {G} } }",
        ),
        // A private function does not shadow the type that a glob of its module imports.
        (
            "own-private-function-elsewhere",
            "mod a { #[allow(non_snake_case)] fn PhantomData() {} pub use std::marker::*; } mod s { use crate::a::*; {G} }",
        ),
        // A `use` names what a glob imports: one of its candidates is the standard type.
        (
            "named-by-std-globs",
            "mod p { use std::fmt::*; use std::marker::*; mod s { use super::PhantomData; {G} } }",
        ),
        (
            "named-in-module-by-glob",
            "mod p { use std::marker; mod s { use super::*; use marker::PhantomData; {G} } }",
        ),
        (
            "named-on-two-ways",
            "mod q { pub {STD} } mod r { pub use std::fmt::*; pub use crate::q::*; } mod b { pub use crate::q::PhantomData; } mod c { pub use crate::r::PhantomData; } mod s { use crate::b::*; use crate::c::*; {G} }",
        ),
        (
            "alias-other-param",
            "{STD} type A<T> = PhantomData<T>; #[linear(ghost)] struct G(A<u64>);",
        ),
    ] {
        let program = phantom_program(body);
        let output = run_rsfx("check", &format!("phantom-{name}"), &program);
        assert_eq!(output, "OK\n", "{name}");
    }
}

#[test]
fn a_ghost_may_not_hold_a_type_that_is_only_called_phantom_data() {
    for (name, body) in [
        (
            "own-by-super",
            "mod p { {OWN} pub mod s { use super::*; {G} } }",
        ),
        (
            "own-by-sibling",
            "mod a { {OWN} } mod s { use crate::a::*; {G} }",
        ),
        (
            "own-by-reexport",
            "mod a { {OWN} } mod p { use crate::a::PhantomData; mod s { use super::*; {G} } }",
        ),
        (
            "own-by-reexport-and-std-glob",
            "mod a { {OWN} } mod p { use crate::a::PhantomData; use std::marker::*; mod s { use super::*; {G} } }",
        ),
        (
            "own-here-std-parent",
            "mod p { {STD} mod s { use super::*; {OWN} {G} } }",
        ),
        (
            "own-here-std-glob",
            "mod s { use std::marker::*; {OWN} {G} }",
        ),
        (
            "own-parent-std-glob-there",
            "mod p { use std::marker::*; {OWN} mod s { use super::*; {G} } }",
        ),
        (
            "own-parent-other-std-glob-here",
            "mod p { {OWN} mod s { use std::fmt::*; use super::*; {G} } }",
        ),
        (
            "alias-to-data",
            "mod p { type PhantomData<T> = Vec<T>; mod s { use super::*; {G} } }",
        ),
        (
            "alias-to-data-std-glob",
            "mod p { use std::marker::*; type PhantomData<T> = Vec<T>; mod s { use super::*; {G} } }",
        ),
        (
            "other-std-as-phantom",
            "mod p { use std::vec::Vec as PhantomData; mod s { use super::*; {G} } }",
        ),
        (
            "macro-own-here",
            "macro_rules! own { () => { {OWN} }; } mod p { {STD} mod s { use super::*; own!(); {G} } }",
        ),
        // A private type shadows what the globs of its module import, also for other modules.
        (
            "own-private-shadows-std-glob",
            "mod a { struct PhantomData<T>(T); pub use std::marker::*; } mod b { pub use std::vec::Vec as PhantomData; } mod s { use crate::a::*; use crate::b::*; {G} }",
        ),
        (
            "own-private-shadows-ghost-glob",
            "mod g { #[linear(ghost)] pub struct D(()); } mod a { struct D(u64); pub use crate::g::*; } mod b { pub struct D(pub u64); } mod s { use crate::a::*; use crate::b::*; #[linear(ghost)] pub struct G(D); }",
        ),
        // Of two globs that import the name, some versions of rustc take the other type.
        (
            "other-by-glob-before-std-glob",
            "mod b { pub use std::vec::Vec as PhantomData; } mod s { use crate::b::*; use std::marker::*; {G} }",
        ),
        (
            "other-by-glob-after-std-glob",
            "mod b { pub use std::vec::Vec as PhantomData; } mod s { use std::marker::*; use crate::b::*; {G} }",
        ),
        // The target of these aliases is their type parameter, and no item of that name.
        (
            "alias-param-paren",
            "#[linear(ghost)] struct D(()); #[allow(unused_parens)] type A<D> = (D); #[linear(ghost)] struct G(A<u64>);",
        ),
        (
            "alias-param-paren-std",
            "{STD} #[allow(unused_parens)] type A<PhantomData> = (PhantomData); #[linear(ghost)] struct G(A<u64>);",
        ),
        (
            "alias-param",
            "{STD} type A<PhantomData> = PhantomData; #[linear(ghost)] struct G(A<u64>);",
        ),
        (
            "alias-param-by-glob",
            "{STD} mod s { use super::*; type A<PhantomData> = PhantomData; #[linear(ghost)] pub struct G(A<u64>); }",
        ),
        (
            "alias-param-ghost",
            "#[linear(ghost)] struct D(()); type A<D> = D; #[linear(ghost)] struct G(A<u64>);",
        ),
    ] {
        let program = phantom_program(body);
        let output = run_rsfx("check", &format!("phantom-{name}"), &program);
        assert!(
            output.contains("error[E0205] main.rsfx:") && output.contains("ghost `G` holds"),
            "{name}: {output}"
        );
    }
}

#[test]
fn a_ghost_unit_struct_is_destructured_by_name_and_is_zero_sized() {
    let program = "#[linear(ghost)]\npub struct Checked;\n#[linear(ghost)]\npub struct WarningsEmitted;\npub fn check(src: &str) -> (Checked, WarningsEmitted) { let _ = src; (Checked, WarningsEmitted) }\npub fn lower(src: &str, proof: Checked) -> String { let Checked = proof; src.to_string() }\npub fn flush_warnings(done: WarningsEmitted) { let WarningsEmitted = done; }\nfn main() with { Console } {\n    let (proof, done) = check(\"a\");\n    flush_warnings(done);\n    println!(\"{} {}\", lower(\"a\", proof), std::mem::size_of::<(Checked, WarningsEmitted)>());\n}\n";
    assert_eq!(run_rsfx("run", "by-name", program), "a 0\n");
}

/// A linear struct on the first 2 lines, to implement traits for.
const PROOF: &str = "#[linear]\npub struct Proof;\n";

/// The body of an `impl Clone`, which replaces `BODY`.
const BODY: &str = "{ fn clone(&self) -> Self { todo!() } }";

/// Returns the diagnostic for an `impl` of `Clone` or `Copy`.
fn clone_or_copy_error(line: usize, trait_name: &str) -> String {
    format!(
        "error[E0202] main.rsfx:{line}: linear struct `Proof` must not implement `{trait_name}`: its value could be used more than once"
    )
}

#[test]
fn an_impl_of_clone_or_copy_for_a_linear_struct_is_rejected() {
    for (at, (code, line, trait_name)) in [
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
        // A glob imports nothing that is private in its source module.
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
        // The type behind a `type` alias may be private where the alias is not.
        (
            "mod m {\n    #[linear]\n    struct Proof;\n    pub type Alias = Proof;\n}\nuse m::*;\nimpl Clone for Alias BODY",
            9,
            "Clone",
        ),
        // The imports of a block take precedence over those of the enclosing scopes.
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
        // A module inside a function sees only its own items and imports.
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
        let output = run_rsfx("check", &format!("copy-{at}"), &program);
        assert!(
            output.starts_with(&clone_or_copy_error(*line, trait_name)),
            "{code}: {output}"
        );
    }

    let program =
        format!("{PROOF}impl Clone for Proof {BODY}\nimpl Copy for Proof {{}}\nfn main() {{}}\n");
    let output = run_rsfx("check", "copy-both", &program);
    for one in [
        clone_or_copy_error(3, "Clone"),
        clone_or_copy_error(4, "Copy"),
    ] {
        assert!(output.contains(&one), "{one}: {output}");
    }

    for (at, args) in ["ghost", "or_error", "ghost, or_error"].iter().enumerate() {
        let program = format!(
            "#[linear({args})]\npub struct Proof;\nimpl Clone for Proof {BODY}\nfn main() {{}}\n"
        );
        let output = run_rsfx("check", &format!("copy-mark-{at}"), &program);
        assert!(
            output.starts_with(&clone_or_copy_error(3, "Clone")),
            "{args}: {output}"
        );
    }
}

/// A `derive` names a macro, which a `use` may rename and no trait shadows.
#[test]
fn deriving_clone_or_copy_under_any_name_is_rejected() {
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
        let output = run_rsfx("check", &format!("copy-derive-{at}"), &program);
        let start = format!("error[E0202] main.rsfx:{line}: linear struct `P` must not derive");
        assert!(output.starts_with(&start), "{program}: {output}");
    }
}

#[test]
fn impls_of_user_traits_or_for_other_types_are_accepted() {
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
        // The target of the alias is its type parameter, and not the linear struct.
        "struct W;\ntype A<Proof> = Proof;\nimpl Clone for A<W> { fn clone(&self) -> Self { W } }",
        "struct W;\nfn f() {\n    type A<Proof> = Proof;\n    impl Clone for A<W> { fn clone(&self) -> Self { W } }\n}",
    ]
    .iter()
    .enumerate()
    {
        let program = format!("{PROOF}{code}\nfn main() {{}}\n");
        let output = run_rsfx("check", &format!("copy-own-{at}"), &program);
        assert_eq!(output, "OK\n", "{code}");
    }
}

#[test]
fn an_impl_drop_for_a_ghost_is_resolved_in_its_scope() {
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
        // The module of the `impl` can see the trait, and the glob in `b` cannot.
        (
            "mod b { pub use crate::q::*; }\nmod q {\n    trait Drop {}\n    pub mod s {\n        use crate::b::*;\n        impl Drop for crate::G { fn drop(&mut self) {} }\n    }\n}",
            8,
        ),
    ]
    .iter()
    .enumerate()
    {
        let program = format!("{ghost}{code}\nfn main() {{}}\n");
        let output = run_rsfx("check", &format!("drop-found-{at}"), &program);
        let start = format!("error[E0205] main.rsfx:{line}: ghost `G` has an `impl Drop`");
        assert!(output.starts_with(&start), "{code}: {output}");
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
        let output = run_rsfx("check", &format!("drop-own-{at}"), &program);
        assert_eq!(output, "OK\n", "{code}");
    }
}

/// A `use ..::*` imports a `use` only if every glob in the chain to it can see that `use`.
#[test]
fn a_glob_imports_a_use_only_where_it_is_visible() {
    let ghost = "#[linear(ghost)]\npub struct G;\nmod a { pub trait Drop {} }\n";
    for (at, (code, line)) in [
        (
            "mod m { use super::a::Drop; }\nuse m::*;\nimpl Drop for G { fn drop(&mut self) {} }",
            6,
        ),
        (
            "mod m { use super::a::*; }\nuse m::*;\nimpl Drop for G { fn drop(&mut self) {} }",
            6,
        ),
        (
            "mod m { use super::a::Drop; }\nfn f() {\n    use m::*;\n    impl Drop for G { fn drop(&mut self) {} }\n}",
            7,
        ),
        (
            "mod m { use super::a::*; }\nfn f() {\n    use m::*;\n    impl Drop for G { fn drop(&mut self) {} }\n}",
            7,
        ),
        // The first glob in the chain cannot see what the last one can.
        (
            "mod m { mod i { pub(super) use crate::a::Drop; } pub use i::*; }\nuse m::*;\nimpl Drop for G { fn drop(&mut self) {} }",
            6,
        ),
        (
            "mod m { mod i { pub use crate::a::Drop; } use i::*; }\nuse m::*;\nimpl Drop for G { fn drop(&mut self) {} }",
            6,
        ),
        // The last glob in the chain cannot see what the first one can.
        (
            "mod m { pub use crate::i::*; }\nmod i { use crate::a::Drop; pub mod c {\n    use crate::m::*;\n    impl Drop for crate::G { fn drop(&mut self) {} }\n} }",
            7,
        ),
        // The private `use` shadows the item of the same name from the glob beside it.
        (
            "mod m { use z::Drop; pub use super::a::*; mod z { pub trait Drop {} } }\nuse m::*;\nimpl Drop for G { fn drop(&mut self) {} }",
            6,
        ),
    ]
    .iter()
    .enumerate()
    {
        let program = format!("{ghost}{code}\nfn main() {{}}\n");
        let output = run_rsfx("check", &format!("glob-hidden-{at}"), &program);
        let start = format!("error[E0205] main.rsfx:{line}: ghost `G` has an `impl Drop`");
        assert!(output.starts_with(&start), "{code}: {output}");
    }

    for (at, code) in [
        "mod m { pub use super::a::Drop; }\nuse m::*;\nimpl Drop for G {}",
        "mod m { pub(crate) use super::a::Drop; }\nuse m::*;\nimpl Drop for G {}",
        "mod m {\n    use super::a::Drop;\n    mod n {\n        use super::*;\n        impl Drop for crate::G {}\n    }\n}",
        // `m` is reached first where its `use` is not visible, and then where it is.
        "mod r { pub use super::m::*; }\nmod m {\n    use super::a::Drop;\n    mod c {\n        use crate::r::*;\n        use super::*;\n        impl Drop for crate::G {}\n    }\n}",
    ]
    .iter()
    .enumerate()
    {
        let program = format!("{ghost}{code}\nfn main() {{}}\n");
        let output = run_rsfx("check", &format!("glob-seen-{at}"), &program);
        assert_eq!(output, "OK\n", "{code}");
    }

    // A `use` that is not visible does not shadow a function of the same name.
    let program = "mod a { pub mod say {} }\nmod m {\n    use super::a::say;\n    pub fn say() with { Console } { println!(\"said\"); }\n}\nuse m::*;\nfn main() { say(); }\n";
    let output = run_rsfx("check", "glob-other-namespace", program);
    assert!(output.starts_with("error[E0101]"), "{output}");

    let start =
        "mod a { #[linear] pub struct T; }\nmod m { use super::a::T; }\nmod o { pub struct T; }\n";
    let clone = "impl Clone for T { fn clone(&self) -> Self { T } }";
    for (at, code) in [
        format!("mod n {{\n    use crate::m::*;\n    use crate::o::*;\n    {clone}\n}}"),
        format!("fn f() {{\n    use m::*;\n    use o::*;\n    {clone}\n}}"),
    ]
    .iter()
    .enumerate()
    {
        let program = format!("{start}{code}\nfn main() {{}}\n");
        let output = run_rsfx("check", &format!("glob-not-linear-{at}"), &program);
        assert_eq!(output, "OK\n", "{code}");
    }
}

/// The visibility limit of a glob applies only until the name it imports has been resolved in the
/// path: an inner glob may then follow a private `use` of its own module, even if the path has the
/// same length.
#[test]
fn glob_visibility_applies_only_to_the_imported_name() {
    let run = "mod z { pub fn run() with { Console } { println!(\"said\"); } }\n";
    let inner = "mod m { pub mod x { use crate::z; pub use z::*; } }\n";
    let linear = "mod z { #[linear] pub struct T; }\n";
    for (at, (first, code, start)) in [
        (run, "use m::*;\nfn main() { x::run(); }", "error[E0101]"),
        (run, "fn main() { use m::*; x::run(); }", "error[E0101]"),
        (
            linear,
            "use m::*;\nimpl Clone for x::T { fn clone(&self) -> Self { todo!() } }\nfn main() {}",
            "error[E0202] main.rsfx:4: linear struct `T` must not implement `Clone`",
        ),
    ]
    .iter()
    .enumerate()
    {
        let program = format!("{first}{inner}{code}\n");
        let output = run_rsfx("check", &format!("glob-inner-{at}"), &program);
        assert!(output.starts_with(start), "{code}: {output}");
    }
}

/// Modules that glob-import each other are still resolved quickly: the number of resolution paths
/// must not grow with every subset of the globs.
#[test]
fn mutually_glob_importing_modules_are_checked() {
    let globs: String = (0..20)
        .map(|at| format!("pub use m{at}::*;\nmod m{at} {{ pub(crate) use super::*; }}\n"))
        .collect();
    let program = format!("{globs}pub fn said() {{}}\nfn main() {{ said(); }}\n");
    assert_eq!(run_rsfx("check", "glob-circle", &program), "OK\n");
}

/// When a call is resolved, a `use ..::*` inside a function imports no private `use` either.
#[test]
fn a_glob_in_a_function_does_not_call_through_a_private_use() {
    let rest = "mod m { use crate::z::run; }\n";
    for (at, (z, o, attribute)) in [
        (
            "pub fn run() with { Console } { println!(\"said\"); }",
            "pub fn run() {}",
            "",
        ),
        (
            "pub fn run() -> Vec<u64> { vec![1] }",
            "pub fn run() {}",
            "#[no_alloc]\n",
        ),
    ]
    .iter()
    .enumerate()
    {
        let program = format!(
            "mod z {{ {z} }}\nmod o {{ {o} }}\n{rest}{attribute}fn f() {{ use m::*; use o::*; run(); }}\nfn main() {{ f(); }}\n"
        );
        let output = run_rsfx("check", &format!("glob-call-{at}"), &program);
        assert_eq!(output, "OK\n", "{program}");
    }
}

const PARTS_PRELUDE: &str = r#"#![allow(unused, clippy::all)]
#[linear]
struct Token {
    id: u32,
}

struct Fixed(Token);
struct Wrap<T> {
    inner: T,
}
struct Pair {
    a: Token,
    b: Token,
}
struct Holder {
    slot: Option<Token>,
    n: u32,
}
struct Bag {
    items: Vec<Token>,
}
#[linear]
struct Sealed {
    t: Token,
}
struct Closed {
    t: Token,
}
impl Drop for Closed {
    fn drop(&mut self) {}
}
type Alias = Token;
struct Aliased {
    a: Token,
    b: Alias,
}

fn make() -> Token with {} {
    Token { id: 1 }
}
fn maybe() -> Option<Token> with {} {
    Some(Token { id: 1 })
}
fn read() -> Result<Token, u32> with {} {
    Ok(Token { id: 1 })
}
fn both() -> Result<Token, Token> with {} {
    Ok(Token { id: 1 })
}
fn spend(token: Token) -> u32 with {} {
    let Token { id } = token;
    id
}
fn spend_opt(o: Option<Token>) -> u32 with {} {
    match o {
        Some(t) => spend(t),
        None => 0,
    }
}
fn fill(o: &mut Option<Token>) with {} {
    *o = maybe();
}
impl Token {
    fn bump(&mut self) with {} {
        self.id += 1;
    }
}
impl Holder {
    fn reset(&mut self) with {} {
        self.slot = maybe();
    }
}
fn holder() -> Holder with {} {
    Holder { slot: maybe(), n: 1 }
}
fn pair() -> Pair with {} {
    Pair { a: make(), b: make() }
}
"#;

/// Checks one program with a function `f{n} -> u32` for each `(parameters, body)`, and returns
/// the output and the numbers of the functions that it rejects.
fn check_functions(name: &str, functions: &[(&str, &str)]) -> (String, Vec<usize>) {
    let mut program = PARTS_PRELUDE.to_string();
    for (at, (params, body)) in functions.iter().enumerate() {
        program += &format!("fn f{at}({params}) -> u32 with {{}} {{\n    {body}\n}}\n");
    }
    program += "fn main() {}\n";
    let output = run_rsfx("check", name, &program);
    let rejected = (0..functions.len())
        .filter(|at| output.contains(&format!("in function `f{at}`")))
        .collect();
    (output, rejected)
}

fn all_accepted(name: &str, functions: &[(&str, &str)]) {
    let (output, _) = check_functions(name, functions);
    assert_eq!(output, "OK\n");
}

fn all_dropped(name: &str, functions: &[(&str, &str)]) {
    let (output, rejected) = check_functions(name, functions);
    assert_eq!(
        rejected,
        (0..functions.len()).collect::<Vec<_>>(),
        "{output}"
    );
    let errors = output.lines().filter(|line| line.starts_with("error["));
    for line in errors {
        assert!(line.starts_with("error[E0201]"), "{output}");
    }
}

#[test]
fn a_linear_value_moved_out_of_a_field_is_consumed() {
    all_accepted(
        "moved-out",
        &[
            ("", "let held = Fixed(make()); spend(held.0)"),
            ("", "let held = Wrap { inner: make() }; spend(held.inner)"),
            ("", "let held = (make(), 1); spend(held.0)"),
            (
                "",
                "let held = Wrap { inner: make() }; let t = held.inner; spend(t)",
            ),
            ("", "let held = pair(); spend(held.a) + spend(held.b)"),
            (
                "",
                "let held = (pair(), true); spend(held.0.a) + spend(held.0.b)",
            ),
            (
                "c: bool",
                "let held = Fixed(make()); if c { spend(held.0) } else { let t = held.0; spend(t) }",
            ),
            ("w: Box<Fixed>", "spend(w.0)"),
            (
                "",
                "let held = holder(); let n = held.n; n + spend_opt(held.slot)",
            ),
            ("", "let mut h = holder(); spend_opt(h.slot.take())"),
            (
                "",
                "let mut h = holder(); spend_opt(std::mem::take(&mut h.slot))",
            ),
            (
                "",
                "let b = Bag { items: vec![make()] }; b.items.into_iter().map(spend).sum()",
            ),
            (
                "",
                "let held = pair(); let again = Pair { a: make(), ..held }; \
                 spend(held.a) + spend(again.a) + spend(again.b)",
            ),
            (
                "",
                "let held = Wrap { inner: Fixed(make()) }; spend(held.inner.0)",
            ),
            (
                "",
                "let mut held = Fixed(make()); let n = spend(held.0); held.0 = make(); n + spend(held.0)",
            ),
            (
                "",
                "let mut h = holder(); let n = spend_opt(h.slot); h.slot = None; n",
            ),
            (
                "c: bool",
                "let mut held = Fixed(make()); while c { spend(held.0); held.0 = make(); } spend(held.0)",
            ),
            (
                "",
                "let held = Fixed(make()); let c = move || spend(held.0); c()",
            ),
            (
                "",
                "let mut h = holder(); while let Some(t) = h.slot.take() { spend(t); } 0",
            ),
            // A `&mut` borrow may change the value, but is taken not to replace it.
            (
                "",
                "let mut held = Fixed(make()); held.0.bump(); spend(held.0)",
            ),
        ],
    );
}

#[test]
fn a_linear_value_left_in_a_field_is_dropped() {
    all_dropped(
        "left-in-a-field",
        &[
            (
                "c: bool",
                "let held = Fixed(make()); if c { spend(held.0); } 0",
            ),
            ("", "let held = pair(); spend(held.a)"),
            ("", "let held = (make(), make()); spend(held.1)"),
            (
                "c: bool",
                "let held = pair(); if c { spend(held.a) } else { spend(held.b) }",
            ),
            ("", "let held = Fixed(make()); let r = &held.0; r.id"),
            ("", "let held = holder(); held.n"),
            (
                "",
                "let held = Fixed(make()); match held.0 { ref t => t.id }",
            ),
            (
                "",
                "let held = (Fixed(make()), 1); match held.0 { Fixed(ref t) => t.id }",
            ),
            (
                "",
                "let mut held = Fixed(make()); let n = spend(held.0); held.0 = make(); n",
            ),
            (
                "",
                "let mut held = Fixed(make()); held.0 = make(); spend(held.0)",
            ),
            (
                "c: bool",
                "let mut held = Fixed(make()); if c { held.0 = make(); } spend(held.0)",
            ),
            (
                "c: bool",
                "let mut held = Fixed(make()); if c { spend(held.0); } held.0 = make(); spend(held.0)",
            ),
            (
                "c: bool",
                "let mut held = Fixed(make()); while c { held.0 = make(); } spend(held.0)",
            ),
            ("", "let held = Sealed { t: make() }; spend(held.t)"),
            ("", "let held = Closed { t: make() }; let r = &held.t; r.id"),
            (
                "",
                "let held = Aliased { a: make(), b: make() }; spend(held.a)",
            ),
            (
                "",
                "let held = pair(); let again = Pair { a: make(), ..held }; spend(again.a) + spend(again.b)",
            ),
            (
                "c: bool",
                "let held = Fixed(make()); match held.0 { t if c => spend(t), _ => 0 }",
            ),
            (
                "c: bool",
                "let h = holder(); loop { if c { break; } spend_opt(h.slot); break; } 0",
            ),
            (
                "c: bool",
                "let mut h = holder(); loop { if c { break; } spend_opt(h.slot.take()); } 0",
            ),
            (
                "c: bool",
                "let mut h = holder(); while c { spend_opt(h.slot.take()); h.slot = maybe(); } 0",
            ),
            // A place that was only emptied can get a new value.
            (
                "",
                "let mut h = holder(); let n = spend_opt(h.slot.take()); h.slot.insert(make()); n",
            ),
            (
                "",
                "let mut h = holder(); let n = spend_opt(h.slot.take()); fill(&mut h.slot); n",
            ),
            (
                "",
                "let mut h = holder(); let n = spend_opt(h.slot.take()); h.reset(); n",
            ),
            (
                "",
                "let mut h = holder(); let n = spend_opt(h.slot.take()); \
                 let ref mut r = h.slot; *r = maybe(); n",
            ),
            // Methods that drop the value, or leave it where it is.
            (
                "",
                "let mut h = holder(); spend_opt(h.slot.replace(make()))",
            ),
            ("", "let h = holder(); spend_opt(h.slot.filter(|_| false))"),
            ("", "let h = holder(); h.slot.map(drop); 0"),
            ("", "let h = holder(); h.slot.map(std::mem::forget); 0"),
            ("", "let h = holder(); h.slot.unwrap().id"),
            (
                "",
                "let mut b = Bag { items: vec![make()] }; b.items.clear(); 0",
            ),
            (
                "",
                "let mut b = Bag { items: vec![make()] }; b.items.drain(..); 0",
            ),
            (
                "",
                "let b = Bag { items: vec![make()] }; b.items.into_boxed_slice(); 0",
            ),
            (
                "",
                "let held = (Fixed(make()), 1); match held.0 { Fixed(_) => 0 }",
            ),
            (
                "",
                "let h = holder(); let g = || match h.slot { None => {} Some(_) => panic!() }; 0",
            ),
        ],
    );
}

#[test]
fn the_field_that_is_left_is_named() {
    let (output, _) = check_functions("left-named", &[("", "let held = pair(); spend(held.a)")]);
    assert!(
        output.contains("is dropped without being consumed: `held.b` is not moved out of it"),
        "{output}"
    );
}

#[test]
fn a_linear_value_moved_out_of_a_field_of_a_temporary_is_consumed() {
    all_accepted(
        "temporary-field",
        &[
            ("o: Option<Fixed>", "spend(o.unwrap().0)"),
            ("", "spend(Fixed(make()).0)"),
            ("", "spend(Wrap { inner: make() }.inner)"),
            ("", "let t = Wrap { inner: make() }.inner; spend(t)"),
            ("o: Option<Wrap<Fixed>>", "spend(o.unwrap().inner.0)"),
        ],
    );
    all_dropped(
        "temporary-field-left",
        &[
            ("", "spend(pair().a)"),
            ("o: Option<Fixed>", "let r = &o.unwrap().0; r.id"),
            ("o: Option<Fixed>", "o.unwrap().0.id"),
            ("o: Option<Fixed>", "let _ = o.unwrap().0; 0"),
            ("o: Option<Fixed>", "o.unwrap().0; 0"),
            ("o: Option<Fixed>", "o.unwrap().0.bump(); 0"),
            ("o: Option<Fixed>", "o.unwrap().0 = make(); 0"),
            ("", "holder().n"),
            (
                "",
                "spend_opt(holder().slot) + spend(Sealed { t: make() }.t)",
            ),
        ],
    );
}

#[test]
fn a_place_that_a_test_shows_to_be_empty_needs_no_consumption() {
    all_accepted(
        "shown-empty",
        &[
            (
                "",
                "let held = maybe(); if held.is_none() { return 0; } spend(held.unwrap())",
            ),
            (
                "",
                "let held = maybe(); if held.is_some() { spend(held.unwrap()) } else { 0 }",
            ),
            (
                "",
                "let held = read(); if held.is_err() { return 0; } \
                 match held { Ok(t) => spend(t), Err(_) => 0 }",
            ),
            (
                "",
                "let held = maybe(); if !held.is_some() { return 0; } spend(held.unwrap())",
            ),
            (
                "c: bool",
                "let held = maybe(); if c && held.is_some() { spend_opt(held) } else { spend_opt(held) }",
            ),
            (
                "",
                "let held = maybe(); if held.as_ref().is_none() { return 0; } spend(held.unwrap())",
            ),
            (
                "",
                "let held = maybe(); match &held { Some(_) => {} None => return 0 } spend(held.unwrap())",
            ),
            (
                "",
                "let held = maybe(); let Some(_) = &held else { return 0; }; spend(held.unwrap())",
            ),
            (
                "",
                "let held = maybe(); if let None = held.as_ref() { return 0; } spend(held.unwrap())",
            ),
            (
                "",
                "let held = maybe(); if matches!(held, None) { return 0; } spend(held.unwrap())",
            ),
            (
                "v: Vec<Option<Token>>",
                "let mut n = 0; for o in v { if o.is_none() { continue; } n += spend(o.unwrap()); } n",
            ),
            (
                "",
                "let mut o = maybe(); let mut n = 0; while o.is_some() { n += spend(o.take().unwrap()); } n",
            ),
            (
                "",
                "let mut o = maybe(); if o.is_none() { return 0; } spend_opt(o.take())",
            ),
            (
                "",
                "let mut o = maybe(); if o.is_none() { o = maybe(); } spend_opt(o)",
            ),
            (
                "",
                "let h = holder(); if h.slot.is_none() { return 0; } spend(h.slot.unwrap())",
            ),
            (
                "",
                "let held = maybe(); let g = move || { if held.is_none() { return 0; } spend(held.unwrap()) }; g()",
            ),
            // The arm that has moved the value out needs no mark of its own for a later borrow.
            (
                "",
                "let mut o = maybe(); match o { Some(t) => spend(t), None => { let r = &mut o; 0 } }",
            ),
        ],
    );
}

#[test]
fn a_test_that_does_not_show_emptiness_changes_nothing() {
    all_dropped(
        "not-shown-empty",
        &[
            (
                "",
                "let held = maybe(); if held.is_some() { return 0; } spend_opt(held)",
            ),
            ("", "let held = maybe(); if held.is_none() { return 0; } 1"),
            (
                "",
                "let held = read(); if held.is_ok() { return 0; } match held { Ok(t) => spend(t), Err(e) => e }",
            ),
            (
                "",
                "let held = both(); if held.is_err() { return 0; } \
                 match held { Ok(t) => spend(t), Err(t) => spend(t) }",
            ),
            (
                "c: bool",
                "let held = maybe(); if held.is_none() || c { return 0; } spend_opt(held)",
            ),
            (
                "c: bool",
                "let held = maybe(); if !(held.is_some() && c) { return 0; } spend_opt(held)",
            ),
            (
                "",
                "let held = maybe(); if held.is_none() == false { return 0; } spend_opt(held)",
            ),
            (
                "",
                "let mut held = maybe(); if held.is_none() { held = maybe(); return 0; } spend_opt(held)",
            ),
            (
                "",
                "let mut held = maybe(); if held.is_none() { fill(&mut held); return 0; } spend_opt(held)",
            ),
            (
                "",
                "let mut h = holder(); if h.slot.is_none() { fill(&mut h.slot); } 0",
            ),
            (
                "",
                "let mut held = maybe(); if held.is_none() { let mut g = || held = maybe(); g(); return 0; } spend_opt(held)",
            ),
            (
                "",
                "let held = maybe(); match &held { Some(_) => return 0, None => {} } spend_opt(held)",
            ),
            (
                "c: bool",
                "let held = maybe(); match &held { None => {} Some(_) if c => {} Some(_) => return 0 } spend_opt(held)",
            ),
            (
                "c: bool",
                "let held = maybe(); match &held { None if c => return 0, _ => {} } 1",
            ),
            (
                "",
                "let held = maybe(); match &held { Some(held) => return held.id, None => {} } spend_opt(held)",
            ),
            (
                "",
                "let held = maybe(); if let Some(_) = &held { return 0; } spend_opt(held)",
            ),
            (
                "",
                "let held = maybe(); let None = &held else { return 0; }; spend_opt(held)",
            ),
            (
                "",
                "let held = maybe(); if matches!(held, Some(_)) { return 0; } spend_opt(held)",
            ),
            (
                "",
                "let held = maybe(); let g = || { if held.is_some() { return; } }; g(); 0",
            ),
            (
                "",
                "let h = holder(); let g = || { let Some(_) = h.slot else { return; }; }; 0",
            ),
            (
                "v: Vec<Option<Token>>",
                "for o in v { if o.is_some() { continue; } } 0",
            ),
        ],
    );
}

#[test]
fn a_method_of_another_type_shows_no_emptiness() {
    let program = "#[linear]\nstruct T;\nstruct W(Option<T>);\nimpl W { fn is_none(&self) -> bool with {} { true } }\nfn f(w: W) with {} { if w.is_none() { return; } let W(o) = w; match o { Some(T) => {} None => {} } }\nfn main() {}\n";
    let output = run_rsfx("check", "own-is-none", program);
    assert!(output.starts_with("error[E0201]"), "{output}");
}

#[test]
fn the_clone_of_a_reference_to_a_type_without_clone_is_a_reference() {
    all_accepted(
        "clone-of-reference",
        &[
            ("x: &Token", "let again = x.clone(); again.id"),
            ("x: &Token", "let again = x.to_owned(); again.id"),
            ("x: &Token", "let again = Clone::clone(&x); again.id"),
            ("x: &Fixed", "let again = x.clone(); again.0.id"),
            ("x: &Box<Token>", "let again = x.clone(); again.id"),
            (
                "x: &Option<Token>",
                "match x.clone() { Some(t) => t.id, None => 0 }",
            ),
            (
                "x: &Option<Token>",
                "match x.as_ref().map(|t| t.clone()) { Some(t) => t.id, None => 0 }",
            ),
            (
                "x: Option<&Token>",
                "let again = x.clone(); again.map_or(0, |t| t.id)",
            ),
            ("x: Option<&Token>", "let again = x.clone(); 1"),
            (
                "x: Result<&Token, u32>",
                "match x.clone() { Ok(t) => t.id, Err(e) => e }",
            ),
        ],
    );
}

#[test]
fn a_clone_that_makes_a_value_is_still_one() {
    // `Copy` is linear for what it holds and has a `clone`; a method `clone` of a trait makes a
    // value too.
    for (name, item) in [
        (
            "clone-impl",
            "struct Copy { t: T }\nimpl Clone for Copy { fn clone(&self) -> Self { Copy { t: T } } }",
        ),
        (
            "clone-of-a-trait",
            "struct Copy { t: T }\ntrait Again { fn clone(&self) -> Copy; }\nimpl Again for Copy { fn clone(&self) -> Copy { Copy { t: T } } }",
        ),
    ] {
        let program = format!(
            "#[linear]\nstruct T;\n{item}\nfn f(x: &Copy) with {{}} {{ let again = x.clone(); }}\nfn main() {{}}\n"
        );
        let output = run_rsfx("check", name, &program);
        assert!(output.starts_with("error[E0201]"), "{output}");
    }
}

/// A pattern that destructures a field with no move in Rust leaves it in place, where moving it out
/// would use its value again.
#[test]
fn moving_out_a_field_destructured_in_place_consumes_nothing() {
    all_dropped(
        "field-destructured-in-place",
        &[
            (
                "",
                "let held = Fixed(make()); let n; Token { id: n } = held.0; n + spend(held.0)",
            ),
            (
                "",
                "let held = Fixed(make()); let mut n; Token { id: n } = held.0; Token { id: n } = held.0; n",
            ),
        ],
    );
}
