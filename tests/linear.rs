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
        // The pattern of the struct is inside of another one, or may not match.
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
        // A name that is bound inside of a variant.
        "pub enum K { A(u64), B }\n#[linear]\npub struct S { k: K }\nfn u(s: Option<S>) -> u64 { s.map_or(0, |s| { let S { .. } = s; 1 }) }\nfn f(s: Option<S>) -> u64 { let n = match s { Some(S { k: K::A(n) }) => n, _ => 0 }; u(s) + n }",
        // Cases that differ only in what they matched.
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(x: Option<T>) -> u64 { let n = match x { Some(T { id: 0 }) | Some(T { id: 1 }) => 1, _ => 0 }; n + u(x) }",
        "#[linear]\npub struct N { id: u64, n: u64 }\nfn u(x: Option<N>) -> u64 { x.map_or(0, |x| { let N { id, n } = x; id + n }) }\nfn f(x: Option<N>) -> u64 { let n = match x { Some(N { id: 0, n }) | Some(N { id: 1, n }) => n, _ => 0 }; n + u(x) }",
        // An array has as many items as its pattern.
        "#[linear]\npub struct S { p: [u64; 2] }\nfn u(x: Option<S>) -> u64 { x.map_or(0, |x| { let S { p } = x; p[0] }) }\nfn f(x: Option<S>) -> u64 { let n = match x { Some(S { p: [a, b] }) => a + b, None => 0 }; n + u(x) }",
        // The struct by another name.
        "mod m { #[linear] pub struct Q { pub id: u64 } }\nuse m::Q as R;\nfn go(q: R) -> u64 { let R { id } = q; id }\nfn f(q: R) -> u64 { let R { id } = q else { return 0 }; go(q) + id }",
        "mod m { #[linear] pub struct Q { pub id: u64 } }\nuse m::Q as R;\nfn go(q: R) -> u64 { let R { id } = q; id }\nfn f(q: R) -> u64 { let (R { id: 0 } | R { .. }) = q else { return 0 }; go(q) }",
        // In a loop and a closure, where nobody can tell when the value is let go.
        "fn f(x: Option<T>) -> u64 { let mut n = 0; loop { match x { Some(T { id }) => n += id, None => return n } if n > 9 { return n; } } }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(x: (T, u64)) -> u64 { let n = { let (T { id }, n) = x; id + n }; eat(x.0) + n }",
        // A function in the body, with a parameter of the name of a variable around it.
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(x: &T) -> u64 { fn g(x: Option<T>) -> u64 { let n = match x { Some(T { id }) => id, None => 0 }; n + u(x) } g(None) + x.id }",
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
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(x: Option<Option<T>>) -> u64 { match x { Some(n) if match n { Some(T { id }) => id > 3, None => false } => u(n), Some(n) => u(n), None => 0 } }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(x: Option<Option<T>>) -> u64 { match x { Some(n) if let Some(T { id: 3 }) = n => u(n), Some(n) => u(n), None => 0 } }",
        // It is only looked at.
        "impl H { fn f(&self) -> u64 { let G(_) = self.g; 1 } }",
        "fn f(t: &T) -> u64 { let T { id } = t; *id }",
        "impl T { const fn f(self) -> u64 { let T { id } = self; id } }",
        "impl Go for A { fn go(&self, t: T) -> u64 { let T { id } = t; id } }",
        // Inside of another pattern.
        "fn f(p: (T, u64)) -> u64 { let (T { id }, _) = p; p.1 + id }",
        "#[linear]\npub struct S { name: String }\nfn f(x: Option<S>) -> usize { match x { Some(S { name }) => name.len(), None => 0 } }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(x: Option<T>) -> u64 { match x { Some(T { id: 0 }) => 0, t => u(t) } }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(x: Option<T>) -> u64 { match x { Some(T { id: n @ 1..=5 }) => n, t => u(t) } }",
        "fn f(x: Option<T>) -> u64 {\n    match x {\n        Some(T {\n            id,\n        }) => id,\n        None => 0,\n    }\n}",
        // A reference that leaves the arm.
        "fn f(x: Option<T>) -> u64 { let n = match x { Some(T { ref id }) => id, None => &0 }; *n }",
        "fn f(x: Option<T>) -> u64 { let n = { match x { Some(T { ref id }) => id, None => &0 } }; *n }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(mut x: Option<T>) -> u64 { let n = match x { Some(T { ref mut id }) => { *id += 1; *id } None => 0 }; x = None; n + u(x) }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(x: Option<T>) -> u64 { match x { Some(T { ref id }) if *id > 0 => *id, t => u(t) } }",
        // No statement starts with these, or there is none to stand in front of.
        "fn f(x: Option<T>) -> u64 { 1 + match x { Some(T { id }) => id, None => 0 } }",
        "fn f(x: Option<T>) -> u64 { let mut n = 0; while match x { Some(T { id }) => id > 0, None => false } { n += 1; break; } n }",
        "const X: Option<T> = None;\nconst M: u64 = match X { Some(T { id }) => id, None => 0 };\nfn f() -> u64 { M }",
        "fn f(x: Option<T>) -> u64 { let g = || match x { Some(T { id }) => id, None => 0 }; g() }",
        // Each round has its own value, or there is one round.
        "fn f(x: Option<T>) -> u64 { loop { match x { Some(T { id }) => return id, None => return 0 } } }",
        "fn f(x: Option<T>) -> u64 { loop { loop { match x { Some(T { id }) => return id, None => return 0 } } } }",
        "fn f(mut x: Option<T>) -> u64 { let mut n = 0; loop { match x { Some(T { id }) => { n += id; x = if n < 3 { Some(T { id: n + 1 }) } else { None }; } None => break } } n }",
        "fn f(mut x: Option<T>) -> u64 { let mut n = 0; while let Some(T { id }) = x && id > 3 { n += id; x = None; } n }",
        "fn f(x: Result<T, T>) -> u64 { match x { Ok(T { id }) | Err(T { id }) => id } }",
        // What is left as it is.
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
        // What can fail beside a name, and around one.
        "#[linear]\npub struct S { id: u64, name: String }\nfn f(x: Option<S>) -> usize { match x { Some(S { id: 0, name }) => name.len(), Some(S { name, .. }) => name.len(), None => 0 } }",
        "pub enum K { A(u64), B(u64) }\n#[linear]\npub struct S { k: K }\nfn f(x: Option<S>) -> u64 { match x { Some(S { k: K::A(n) }) => n, Some(S { k: K::B(n) }) => n, None => 0 } }",
        "pub enum K { A(u64), B(u64) }\n#[linear]\npub struct S { k: K }\nfn f(x: Option<S>) -> u64 { match x { Some(S { k: K::A(n) | K::B(n) }) => n, None => 0 } }",
        "pub enum K { A(u64) }\n#[linear]\npub struct S { k: K }\nfn f(x: Option<S>) -> u64 { match x { Some(S { k: K::A(n) }) => n, None => 0 } }",
        "#[linear]\npub struct S { k: Option<u64> }\nfn f(x: Option<S>) -> u64 { match x { Some(S { k: Some(n) }) => n, Some(S { k: None }) => 0, None => 0 } }",
        // No value is of the other variant.
        "#[linear]\npub struct S { k: Result<u64, std::convert::Infallible> }\nfn f(x: Option<S>) -> u64 { match x { Some(S { k: Ok(n) }) => n, None => 0 } }",
        "pub enum Never {}\npub enum K<X> { A(u64), B(X, u64) }\n#[linear]\npub struct S { k: K<(u64, Never)> }\nfn f(x: Option<S>) -> u64 { match x { Some(S { k: K::A(n) }) => n, None => 0 } }",
        // The place may be behind a reference: rsfx does not know its type.
        "pub struct W { t: Option<T> }\nfn same<X>(x: X) -> X { x }\nfn f(s: &W) -> u64 { let s = same(s); match s.t { Some(T { id }) => id, None => 0 } }",
        "pub struct W { t: Option<T> }\nfn f(c: &'static std::sync::OnceLock<W>) -> u64 { let Some(s) = c.get() else { return 0 }; match s.t { Some(T { id }) => id, None => 0 } }",
        "pub struct W { t: Option<T> }\ntrait Has { type X; fn has(&self) -> &Self::X; }\nfn f<B: Has<X = W>>(b: &B) -> u64 { let s = b.has(); match s.t { Some(T { id }) => id, None => 0 } }",
        "pub struct W { t: Option<T> }\nfn f<D: std::ops::Deref<Target = W>>(s: D) -> u64 { match s.t { Some(T { id }) => id, None => 0 } }",
        "pub struct W { t: Option<T> }\nfn f(s: impl std::ops::Deref<Target = W>) -> u64 { match s.t { Some(T { id }) => id, None => 0 } }",
        "fn f() { struct I { t: Option<T> } impl I { fn g(&self) -> u64 { match self.t { Some(T { id }) => id, None => 0 } } } }",
        // A name with a capital that binds.
        "#[linear]\npub struct S { name: String }\n#[allow(non_snake_case)]\nfn f(x: Option<S>) -> usize { match x { Some(S { name: X }) => X.len(), None => 0 } }",
        // One struct with two types in it.
        "#[linear]\npub struct S<X> { x: X }\nfn f(r: Result<S<u8>, S<u16>>) -> u64 { match r { Ok(S { .. }) | Err(S { .. }) => 1 } }",
        // A reference that leaves an inner block, a loop, or an arm without a block.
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
        let program = format!("#![deny(warnings)]\n#![allow(dead_code)]\n{TWICE}{code}\nfn main() {{}}\n");
        let said = said_by("check", &format!("once-{at}"), &program);
        assert_eq!(said, "OK\n", "{code}");
    }
}

/// What the programs that use a value again start with. Their code starts on line 10.
const AGAIN: &str = "#[linear]\npub struct T { id: u64 }\n#[linear]\npub struct S { id: u64, name: String }\n#[linear]\npub struct D { id: u64 }\nimpl Drop for D { fn drop(&mut self) {} }\nfn eat(t: T) -> u64 { let T { id } = t; id }\nfn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\n";

/// Rust moves nothing here, and a move cannot be written: rsfx refuses the second use itself.
#[test]
fn a_use_after_a_pattern_that_cannot_move_is_refused() {
    for (at, (code, start)) in [
        (
            "fn f(x: Option<T>) -> u64 {\n    let mut n = 0;\n    while let Some(T { id }) = x {\n        n += id;\n        if n > 9 { break; }\n    }\n    n\n}",
            "main.rsfx:12: linear value `x` in function `f` is used again in the next round of the loop, but the pattern on line 12 took it apart",
        ),
        (
            "fn f(x: Option<T>) -> u64 {\n    let mut n = 0;\n    while let Some(T { id }) = x { n = id; break; }\n    n + u(x)\n}",
            "main.rsfx:13: linear value `x` in function `f` is used again, but the pattern on line 12 took it apart",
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
        // What a guard looks at.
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
        // A `return` in a closure or an `async` block leaves only that.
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
        // Behind a `let`, with and without an `else`.
        (
            "fn f(mut p: (T, u64)) -> u64 { let (T { ref mut id }, _) = p; *id += 1; let k = *id; k + eat(p.0) }",
            "main.rsfx:10: linear value `p` in function `f` is used again, but the pattern on line 10 took it apart",
        ),
        (
            "fn f(mut x: Option<T>) -> u64 { let Some(T { ref mut id }) = x else { return 0; }; *id += 1; let k = *id; k + u(x) }",
            "main.rsfx:10: linear value `x` in function `f` is used again, but the pattern on line 10 took it apart",
        ),
        // An assignment takes it apart, also where a place in it is no name.
        (
            "fn f(t: T) -> u64 { let n; T { id: n } = t; n + eat(t) }",
            "main.rsfx:10: linear value `t` in function `f` is used again, but the pattern on line 10 took it apart",
        ),
        (
            "fn f(p: (T, u64)) -> u64 { let mut a = (0, 0); (T { id: a.0 }, a.1) = p; a.0 + a.1 + eat(p.0) }",
            "main.rsfx:10: linear value `p` in function `f` is used again, but the pattern on line 10 took it apart",
        ),
        (
            "fn f(t: T) -> u64 { let mut n; let mut s = 0; loop { T { id: n } = t; s += n; if s > 9 { return s; } } }",
            "main.rsfx:10: linear value `t` in function `f` is used again in the next round of the loop, but the pattern on line 10 took it apart",
        ),
        // The guard of an arm took it: a later arm, whatever it does with it, and the arm itself.
        (
            "fn f(t: Option<T>) -> u64 {\n    match t {\n        Some(_) if (if let Some(T { id }) = t { id > 5 } else { false }) => 1,\n        Some(T { id }) => id,\n        None => 0,\n    }\n}",
            "main.rsfx:13: linear value `t` in function `f` is used again, but the pattern on line 12 took it apart",
        ),
        (
            "fn f(t: Option<T>) -> u64 { match t { Some(_) if (if let Some(T { id }) = t { id > 5 } else { false }) => 1, Some(t) => eat(t), None => 0 } }",
            "main.rsfx:10: linear value `t` in function `f` is used again, but the pattern on line 10 took it apart",
        ),
        (
            "fn f(t: Option<T>) -> u64 { match t { Some(_) if (if let Some(T { id }) = t { id > 5 } else { false }) => 1, Some(T { ref id }) => *id, None => 0 } }",
            "main.rsfx:10: linear value `t` in function `f` is used again, but the pattern on line 10 took it apart",
        ),
        (
            "fn f(t: Option<T>) -> u64 { match t { Some(_) if let Some(T { id }) = t && id > 5 => id, t => u(t) } }",
            "main.rsfx:10: linear value `t` in function `f` is used again, but the pattern on line 10 took it apart",
        ),
        (
            "fn f(t: Option<T>) -> u64 { match t { Some(T { id }) if (if let Some(T { id: k }) = t { k > 5 } else { false }) => id, _ => 0 } }",
            "main.rsfx:10: linear value `t` in function `f` is used again, but the pattern on line 10 took it apart",
        ),
        // A closure or an `async` block that gives a new value may never run.
        (
            "fn f(mut x: Option<T>, k: u64) -> u64 { let mut n = 0; while let Some(T { id }) = x { n = id; break; } { let mut g = || { x = None; }; if k > 9 { g(); } } n + u(x) }",
            "main.rsfx:10: linear value `x` in function `f` is used again, but the pattern on line 10 took it apart",
        ),
        (
            "fn f(mut x: Option<T>) -> u64 { let mut n = 0; while let Some(T { id }) = x { n = id; break; } { let g = async { x = None; }; } n + u(x) }",
            "main.rsfx:10: linear value `x` in function `f` is used again, but the pattern on line 10 took it apart",
        ),
        // A loop gives it a new value, but only behind the first use.
        (
            "fn next(n: u64) -> Option<T> { if n > 0 { Some(T { id: n }) } else { None } } fn f(mut x: Option<T>) -> u64 { let mut n = 0; while let Some(T { id }) = x { n = id; break; } loop { n += u(x); if n > 9 { return n; } x = next(n); } }",
            "main.rsfx:10: linear value `x` in function `f` is used again, but the pattern on line 10 took it apart",
        ),
    ]
    .iter()
    .enumerate()
    {
        let program = format!("{AGAIN}{code}\nfn main() {{}}\n");
        let said = said_by("check", &format!("again-{at}"), &program);
        assert!(
            said.contains(&format!("error[E0206] {start}")),
            "{code}: {said}"
        );
        assert_eq!(said.matches("E0206").count(), 1, "{code}: {said}");
    }
}

/// What is not used a second time: another part, a new value, and what is only looked at.
#[test]
fn what_was_not_taken_apart_may_be_used() {
    for (at, code) in [
        // Another part, and nothing at all.
        "#[allow(irrefutable_let_patterns)]\nfn f(p: (T, u64)) -> u64 { let mut n = 0; while let (T { id }, _) = p { n += id; break; } n + p.1 }",
        "#[allow(irrefutable_let_patterns)]\nfn f(p: (T, u64)) -> u64 { let mut n = 0; while let (T { id }, _) = p { n += id; break; } if matches!(p, (_, 3)) { n += 1; } n }",
        "#[allow(irrefutable_let_patterns)]\nfn f(p: (T, u64)) -> u64 { let mut n = 0; while let (T { id }, _) = p { n += id; break; } let _ = p; n }",
        "fn f(t: Option<T>) -> u64 with { Console } { let mut n = 0; while let Some(T { id }) = t { n += id; break; } println!(\"{t}\", t = n); n }",
        "fn f(t: Option<T>) -> u64 with { Console } { let mut n = 0; while let Some(T { id }) = t { n += id; break; } println!(\"{} {}\", n, \"{t}\"); n }",
        "pub enum E { A(T) }\n#[allow(irrefutable_let_patterns, unreachable_patterns)]\nfn f(e: E) -> u64 { let mut n = 0; while let E::A(T { id }) = e { n += id; break; } if matches!(e, E::A(_)) { n += 1; } n }",
        // A new value.
        "#[allow(irrefutable_let_patterns)]\nfn f(mut p: (T, u64)) -> (u64, (T, u64)) { let mut n = 0; while let (T { id }, _) = p { n += id; break; } p.0 = T { id: 1 }; (n, p) }",
        "fn f(mut x: Option<T>) -> (u64, Option<T>) { let mut n = 0; while let Some(T { id }) = x { n += id; break; } x = None; (n, x) }",
        "fn f(mut x: Option<T>) -> u64 { let mut n = 0; while let Some(T { id }) = x { n += id; x = if n < 3 { Some(T { id: n + 1 }) } else { None }; } n }",
        // A new value for each place of a pattern on the left of a `=`.
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(mut x: Option<T>) -> u64 { let mut n = 0; while let Some(T { id }) = x { n += id; break; } (x, n) = (None, n + 1); n + u(x) }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(mut x: Option<T>) -> u64 { let mut n = 0; while let Some(T { id }) = x { n += id; break; } (x, _) = (None, 1); n + u(x) }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(mut x: Option<T>) -> u64 { let mut n = 0; while let Some(T { id }) = x { n += id; break; } (.., x) = (1, 2, None); n + u(x) }",
        "fn next(n: u64) -> Option<T> { if n < 9 { Some(T { id: n + 1 }) } else { None } }\nfn f(mut x: Option<T>) -> u64 { let mut n = 0; while let Some(T { id }) = x { (n, x) = (n + id, next(n)); } n }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(mut x: Option<T>, mut y: Option<T>) -> u64 { let mut n = u(y); while let Some(T { id }) = x { n += id; break; } [x, y] = [None, None]; n + u(x) + u(y) }",
        "pub struct P { a: Option<T>, b: u64 }\nfn mk() -> P { P { a: None, b: 1 } }\nfn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(mut x: Option<T>) -> u64 { let mut n = 0; let k; while let Some(T { id }) = x { n += id; break; } P { a: x, b: k } = mk(); n + k + u(x) }",
        "pub struct P(Option<T>, u64);\nfn mk() -> P { P(None, 1) }\nfn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(mut x: Option<T>) -> u64 { let mut n = 0; let k; while let Some(T { id }) = x { n += id; break; } P(x, k) = mk(); n + k + u(x) }",
        // What an assignment does not take apart, and what it takes once.
        "fn f(t: T) -> u64 { let n; T { id: n } = t; n }",
        "fn f(p: (T, u64)) -> u64 { let n; (T { id: n }, _) = p; n + p.1 }",
        "#[allow(irrefutable_let_patterns)]\nfn f(p: (T, u64)) -> u64 { let mut n = 0; while let (T { id }, _) = p { n += id; break; } let k; (.., k) = p; n + k }",
        // The other fields of a struct that only holds a linear one.
        "pub struct W { t: Option<T>, k: u64 }\nfn uw(w: W) -> u64 { let W { t, k } = w; t.map_or(k, eat) }\nfn f(w: W) -> u64 { while let W { t: Some(T { id }), .. } = w { return id + w.k; } uw(w) }",
        "#[linear]\npub struct S { id: u64, name: String }\npub struct W { s: Option<S>, k: u64 }\nfn us(s: Option<S>) -> u64 { s.map_or(0, |s| { let S { id, name } = s; id + name.len() as u64 }) }\nfn uw(w: W) -> u64 { let W { s, k } = w; us(s) + k }\nfn f(w: W) -> u64 { loop { if let W { s: Some(S { id, .. }), .. } = w { return uw(W { s: None, ..w }) + id; } else { return uw(w); } } }",
        "pub struct K { t: T, b: u64 }\nfn uk(k: K) -> u64 { let K { t, b } = k; eat(t) + b }\nfn f(mut k: K) -> u64 { let mut n = 0; while let K { t: T { id }, b: 0..=9 } = k { n += id; k.t = T { id: 1 }; k.b += 5; } n + uk(k) }",
        // Once, and on the ways on which the pattern did not match.
        "fn f(x: Option<T>) -> u64 { let mut n = 0; while let Some(T { id }) = x { n += id; break; } n }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(mut x: Option<T>) -> u64 { match x { Some(T { ref mut id }) => { *id += 1; *id } _ => u(x) } }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(x: Option<T>) -> u64 { match x { Some(T { ref id }) if *id > 3 => *id, _ => u(x) } }",
        // The guard of an arm looks at the value before the pattern of the arm takes it.
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(t: Option<T>) -> u64 { match t { Some(T { ref id }) if t.is_some() && *id > 3 => *id, _ => u(t) } }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(t: Option<T>) -> u64 { match t { Some(T { ref id }) if matches!(t, Some(T { id: 3 })) => *id, _ => u(t) } }",
        "#[linear]\npub struct S { id: u64, name: String }\nfn us(s: Option<S>) -> u64 { s.map_or(0, |s| { let S { id, name } = s; id + name.len() as u64 }) }\nfn f(t: Option<S>) -> u64 { match t { Some(S { id, ref name }) if t.is_some() && !name.is_empty() => id, _ => us(t) } }",
        "pub enum E { A(T), B }\nimpl E { fn ok(&self) -> bool { true } }\nimpl Drop for E { fn drop(&mut self) {} }\nfn f(e: E) -> (u64, Option<E>) { match e { E::A(T { id }) if e.ok() => (id, None), _ => (0, Some(e)) } }",
        "#[linear]\npub struct D { id: u64 }\nfn w(x: Result<T, D>) -> u64 { match x { Ok(t) => eat(t), Err(d) => { let D { id } = d; id } } }\nfn f(x: Result<T, D>) -> u64 { match x { Ok(T { id }) | Err(D { id }) if x.is_ok() && id > 1 => id, _ => w(x) } }",
        "#[linear]\npub struct D { id: u64 }\nimpl Drop for D { fn drop(&mut self) {} }\nfn f(t: Option<D>) -> (u64, Option<D>) { loop { return match t { Some(D { id }) if t.is_some() && id > 1 => (id, None), _ => (0, t) }; } }",
        // The guard takes it for an arm that itself takes nothing, and leaves it on the other way.
        "fn f(t: Option<T>) -> u64 { match t { Some(_) if let Some(T { id }) = t => id, Some(t) => eat(t), None => 0 } }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(t: Option<T>) -> u64 { match t { Some(_) if matches!(t, Some(T { id: 3 })) => u(t), Some(T { id }) => id, None => 0 } }",
        // A function in a body has its own variables.
        "fn f(x: Option<T>) -> u64 { let mut n = 0; while let Some(T { id }) = x { n += id; break; } fn g(x: u64) -> u64 { x + 1 } g(n) }",
        "fn u(t: Option<T>) -> u64 { t.map_or(0, eat) }\nfn f(x: Option<T>) -> u64 { fn g(x: Option<T>) -> u64 { let mut n = 0; while let Some(T { id }) = x { n += id; break; } n } g(None) + u(x) }",
        "macro_rules! m { ($a:ident => $b:expr) => { $a + $b } }\nfn f(t: T) -> u64 { fn g(t: u64) -> u64 { m!(t => 1) } g(1) + eat(t) }",
        "#[effect]\npub trait Clock { fn now(&self) -> u64; }\nfn f(step: impl Fn() -> u64, t: T) -> u64 with { Clock } { fn g(step: fn() -> u64) -> u64 { step() } fn one() -> u64 { 1 } g(one) + step() + eat(t) }",
        // Only looked at, and used once afterwards.
        "fn f(t: T) -> u64 { let three = matches!(t, T { id: 3 }); eat(t) + u64::from(three) }",
        "fn f(v: [T; 1]) -> u64 { let n = match v[0] { T { id } => id }; let [t] = v; eat(t) + n }",
        "pub struct W { t: Option<T> }\nfn f(w: W) -> (u64, W) { let mut n = 0; while let Some(T { id }) = w.t { n += id; break; } (n, w) }",
        "#[allow(irrefutable_let_patterns)]\nfn f(x: Option<T>) -> u64 { match x { Some(n) if let T { id } = n && id > 3 => eat(n), Some(n) => eat(n), None => 0 } }",
    ]
    .iter()
    .enumerate()
    {
        let program = format!("#![deny(warnings)]\n#![allow(dead_code)]\n{TWICE}{code}\nfn main() {{}}\n");
        let said = said_by("check", &format!("looked-{at}"), &program);
        assert_eq!(said, "OK\n", "{code}");
    }
}

/// A use of another variable of the same name, a new value in its place, and a look alone, use no
/// value up.
#[test]
fn a_look_at_a_value_does_not_use_it() {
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
        let program = format!("{TWICE}{code}\nfn main() {{}}\n");
        let said = said_by("check", &format!("look-{at}"), &program);
        assert!(said.contains("error[E0201]"), "{code}: {said}");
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
        said_by("run", "drop", program),
        "(1, true)\n(2, true) false\n(3, true)\ntrue\n(4, true)\n(5, true)\n(true, false)\n(7, true)\n(9, true)\n(10, true)\n(11, true)\n"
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

/// What is held is held where the statement is there, and nowhere else.
#[test]
fn what_is_put_in_front_of_a_statement_is_there_when_the_statement_is() {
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
    let said = said_by("run", "in-front", program);
    assert!(said.ends_with(&format!("3 {n}\n")), "{said}");
}

/// Inside of another pattern, only the way on which it matched moves the value.
#[test]
fn what_an_inner_pattern_takes_apart_is_received_by_it() {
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
    insta::assert_snapshot!(said_by("emit-rust", "received", program), @r"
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

/// In an inner block, a `let` holds the value where its variable is declared.
#[test]
fn what_an_inner_let_takes_apart_is_held_in_front_of_its_block() {
    let program = "#[linear]\nstruct T { id: u64 }\nfn f(t: (T, u64)) -> u64 {\n    let n = { let (T { id }, n) = t; id + n };\n    n\n}\n";
    let said = said_by("emit-rust", "inner-let", program);
    let line = "    let __rsfx_held21; let n = { let (__rsfx_taken21 @ T { id: _ }, n) = t; __rsfx_held21 = __rsfx_taken21; let T { id } = __rsfx_held21; id + n };";
    assert!(said.contains(line), "{said}");
}

/// It matched already: what binds nothing is not asked again, and there is an `else` only where
/// rustc wants one.
#[test]
fn what_is_bound_again_cannot_fail_where_it_does_not_have_to() {
    let program = "#[linear]\nstruct S { id: u64, k: K }\nenum K { A(u64), B }\nfn f(x: Option<S>) -> u64 {\n    match x { Some(S { id: 0, k: K::A(n) }) => n, Some(S { .. }) => 0, None => 0 }\n}\nfn g(x: Option<S>) -> bool {\n    match x { Some(S { id: 0, k }) => matches!(k, K::B), Some(S { .. }) => false, None => false }\n}\n";
    let said = said_by("emit-rust", "again", program);
    for line in [
        "let S { id : _ , k : K :: A (n) } = __rsfx_held21 else { unreachable!() }; n }",
        "let S { id : _ , k } = __rsfx_held21; matches!(k, K::B) }",
    ] {
        assert!(said.contains(line), "{line}: {said}");
    }
    assert!(!said.contains("irrefutable_let_patterns"), "{said}");
}

/// A `ref mut` needs a variable that is `mut`, as in Rust.
#[test]
fn a_struct_that_is_lent_to_change_stays_in_its_variable() {
    let program = "#[linear]\nstruct T { id: u64 }\nfn f(x: Option<T>) -> u64 {\n    match x { Some(T { ref mut id }) => { *id += 1; *id } None => 0 }\n}\nfn main() {}\n";
    let said = said_by("check", "lent", program);
    assert!(said.contains("error[E0596] main.rsfx:4"), "{said}");
}

#[test]
fn a_literal_over_two_lines_leaves_the_lines_as_they_are() {
    let program = "#[linear]\nstruct S { id: u64, name: &'static str }\nfn f(x: Option<S>) -> u64 { match x { Some(S { id, name: \"a\nb\" }) => id, Some(S { id, .. }) => id, None => 0 } }\nfn g() -> u64 { \"x\" }\nfn main() {}\n";
    let said = said_by("check", "lines", program);
    assert!(said.contains("error[E0308] main.rsfx:5"), "{said}");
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

#[test]
fn a_ghost_that_can_be_made_outside_of_its_module_is_warned_of() {
    let program = |held: &str| {
        format!(
            "mod top {{\n#[linear(ghost)]\npub struct Q(());\npub mod a {{\nuse super::*;\n{held}\n}}\n}}\nfn main() {{}}\n"
        )
    };
    let field = "make one of its fields private";
    let unit = "give it a private field (`struct G(());`)";
    for (at, (held, line, instead)) in [
        ("#[linear(ghost)] pub struct G;", 6, unit),
        ("#[linear(ghost)] pub struct G {}", 6, unit),
        ("#[linear(ghost)] pub struct G();", 6, unit),
        ("#[linear(ghost)] pub(crate) struct G;", 6, unit),
        ("#[linear(ghost)] pub(super) struct G;", 6, unit),
        ("#[linear(ghost)] pub(in crate::top) struct G;", 6, unit),
        ("#[linear(ghost)] #[non_exhaustive] pub struct G;", 6, unit),
        ("#[linear(ghost, or_error)] pub struct G;", 6, unit),
        ("#[linear(ghost)] pub struct G { pub n: () }", 6, field),
        ("#[linear(ghost)] pub struct G(pub(crate) ());", 6, field),
        (
            "#[linear(ghost)] pub struct G(pub (), pub(super) ());",
            6,
            field,
        ),
        (
            "#[linear(ghost)] pub struct G<T>(pub std::marker::PhantomData<T>);",
            6,
            field,
        ),
        // Who has a `Q` has not taken the step that `G` stands for.
        ("#[linear(ghost)] pub struct G { pub q: Q }", 6, field),
        // It is said of the line of the struct, and not of its marks.
        ("#[linear(ghost)]\n#[must_use]\npub struct G;", 8, unit),
    ]
    .iter()
    .enumerate()
    {
        let said = said_by("check", &format!("open-{at}"), &program(held));
        let expected = format!(
            "warning[W0407] main.rsfx:{line}: ghost `G` can be made outside of its module `top::a`, so having one proves nothing: {instead}\nOK\n"
        );
        assert_eq!(said, expected, "{held}");
    }

    for (at, held) in [
        "#[linear(ghost)] pub struct G(());",
        "#[linear(ghost)] pub struct G { n: () }",
        "#[linear(ghost)] pub struct G(pub (), ());",
        "#[linear(ghost)] pub struct G(pub(self) ());",
        "#[linear(ghost)] pub struct G(pub(in crate::top::a) ());",
        "#[linear(ghost)] struct G;",
        "#[linear(ghost)] pub(self) struct G;",
        // It may be meant to be made anywhere, and only used up.
        "#[linear] pub struct G { pub n: u64 }",
    ]
    .iter()
    .enumerate()
    {
        let said = said_by("check", &format!("closed-{at}"), &program(held));
        assert_eq!(said, "OK\n", "{held}");
    }

    // Every module sees the private fields of what is at the root.
    let root = "#[linear(ghost)]\npub struct G;\nfn main() {}\n";
    assert_eq!(said_by("check", "open-root", root), "OK\n");

    // The one does not hide the other.
    let holds = program("#[linear(ghost)] pub struct G { pub n: u64 }");
    let said = said_by("check", "open-holds", &holds);
    assert!(
        said.contains("error[E0205] main.rsfx:6: ")
            && said.contains("warning[W0407] main.rsfx:6: "),
        "{said}"
    );
}

/// Where only some of the ways a `#[cfg(..)]` can go have the private field, it is said of the rest.
#[test]
fn a_ghost_that_is_open_in_one_way_is_said_to_be_so_there() {
    let program =
        "mod a {\n#[linear(ghost)]\npub struct G {\n#[cfg(unix)]\nn: (),\n}\n}\nfn main() {}\n";
    let said = said_by("check", "open-way", program);
    assert!(
        said.starts_with("warning[W0407] main.rsfx:3: ") && said.contains("(where `not(unix)`)"),
        "{said}"
    );
}

/// A name alone does not say which struct or trait it is.
#[test]
fn a_ghost_is_told_from_what_has_its_name_in_another_module() {
    let ghost = "mod a { #[linear(ghost)] pub struct Q(()); }\nmod b {\n    pub struct Q(pub u64);\n    #[linear(ghost)] pub struct X(pub Q);\n}\nfn main() {}\n";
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
            "mod a { #[linear(ghost)] pub struct Q(()); }\nmod b { use super::a::Q as R; #[linear(ghost)] pub struct X { r: R, q: crate::a::Q } }\nfn main() {}\n",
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

/// A `use ..::*` brings a `use` only where every glob on the way to it can see that one.
#[test]
fn a_glob_brings_a_use_only_where_it_can_be_seen() {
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
        // The first glob on the way cannot see what the last one can.
        (
            "mod m { mod i { pub(super) use crate::a::Drop; } pub use i::*; }\nuse m::*;\nimpl Drop for G { fn drop(&mut self) {} }",
            6,
        ),
        (
            "mod m { mod i { pub use crate::a::Drop; } use i::*; }\nuse m::*;\nimpl Drop for G { fn drop(&mut self) {} }",
            6,
        ),
        // The last glob on the way cannot see what the first one can.
        (
            "mod m { pub use crate::i::*; }\nmod i { use crate::a::Drop; pub mod c {\n    use crate::m::*;\n    impl Drop for crate::G { fn drop(&mut self) {} }\n} }",
            7,
        ),
        // The private `use` hides what the glob beside it has by the name.
        (
            "mod m { use z::Drop; pub use super::a::*; mod z { pub trait Drop {} } }\nuse m::*;\nimpl Drop for G { fn drop(&mut self) {} }",
            6,
        ),
    ]
    .iter()
    .enumerate()
    {
        let program = format!("{ghost}{code}\nfn main() {{}}\n");
        let said = said_by("check", &format!("glob-hidden-{at}"), &program);
        let start = format!("error[E0205] main.rsfx:{line}: ghost `G` has an `impl Drop`");
        assert!(said.starts_with(&start), "{code}: {said}");
    }

    for (at, code) in [
        "mod m { pub use super::a::Drop; }\nuse m::*;\nimpl Drop for G {}",
        "mod m { pub(crate) use super::a::Drop; }\nuse m::*;\nimpl Drop for G {}",
        "mod m {\n    use super::a::Drop;\n    mod n {\n        use super::*;\n        impl Drop for crate::G {}\n    }\n}",
        // `m` is reached first where its `use` cannot be seen, and then where it can.
        "mod r { pub use super::m::*; }\nmod m {\n    use super::a::Drop;\n    mod c {\n        use crate::r::*;\n        use super::*;\n        impl Drop for crate::G {}\n    }\n}",
    ]
    .iter()
    .enumerate()
    {
        let program = format!("{ghost}{code}\nfn main() {{}}\n");
        let said = said_by("check", &format!("glob-seen-{at}"), &program);
        assert_eq!(said, "OK\n", "{code}");
    }

    // A `use` that cannot be seen hides no function of its name.
    let program = "mod a { pub mod say {} }\nmod m {\n    use super::a::say;\n    pub fn say() with { Console } { println!(\"said\"); }\n}\nuse m::*;\nfn main() { say(); }\n";
    let said = said_by("check", "glob-other-namespace", program);
    assert!(said.starts_with("error[E0101]"), "{said}");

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
        let said = said_by("check", &format!("glob-not-linear-{at}"), &program);
        assert_eq!(said, "OK\n", "{code}");
    }
}

/// What a glob cannot see no longer counts once the name it brings is gone from the path: a glob
/// further in may follow a private `use` of its own module at the same length.
#[test]
fn a_glob_holds_only_for_the_name_it_brings() {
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
        let said = said_by("check", &format!("glob-inner-{at}"), &program);
        assert!(said.starts_with(start), "{code}: {said}");
    }
}

/// Modules that take each other by globs are still followed in a short time: the ways through them
/// must not grow with each set of globs that there is.
#[test]
fn modules_that_take_each_other_by_globs_are_checked() {
    let globs: String = (0..20)
        .map(|at| format!("pub use m{at}::*;\nmod m{at} {{ pub(crate) use super::*; }}\n"))
        .collect();
    let program = format!("{globs}pub fn said() {{}}\nfn main() {{ said(); }}\n");
    assert_eq!(said_by("check", "glob-circle", &program), "OK\n");
}

/// A `use ..::*` inside of a function brings no private `use` either, for what a call may mean.
#[test]
fn a_glob_in_a_function_calls_no_private_use() {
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
        let said = said_by("check", &format!("glob-call-{at}"), &program);
        assert_eq!(said, "OK\n", "{program}");
    }
}
