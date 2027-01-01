//! Types of function bodies that come from more than one place: an assignment after the `let`, the
//! value of a `break`, the type arguments that the fields of a new value determine, and a borrowed
//! capability. Each rule that reads them is run on a program whose type they determine, and on one
//! whose type they leave unknown.

use std::path::Path;
use std::process::Command;

const COMMON: &str = r#"
#[linear] pub struct Token { pub id: u32 }
fn make() -> Token with {} { Token { id: 1 } }
fn spend(t: Token) -> u32 with {} { let Token { id } = t; id }
fn save() -> Result<u32, String> { Ok(1) }
enum Kind { One, Two }
fn kind() -> Kind { Kind::One }
struct Calm; impl Calm { fn grow(&self) -> usize { 1 } fn ok(&self) -> u32 { 1 } }
struct Greedy; impl Greedy { fn grow(&self) -> usize { vec![1].len() } }
struct Wrap<T> { inner: T }
struct Pair<T>(T);
enum Maybe<T> { Has(T), Rec { it: T }, Not }
mod bill { pub fn make() -> super::Bill { super::Bill { total: 1 } } }
pub struct Bill { pub total: u32 }
"#;

/// The codes of the errors and warnings of `rsfx check`, or `OK`.
fn check(name: &str, program: &str) -> String {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("inferred_types")
        .join(name);
    std::fs::create_dir_all(&dir).unwrap();
    let text = format!("{COMMON}{program}\nfn main() {{}}\n");
    std::fs::write(dir.join("main.rsfx"), text).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(&dir)
        .args(["--work-dir", "work", "check", "main.rsfx"])
        .output()
        .unwrap();
    let printed = String::from_utf8(out.stdout).unwrap() + &String::from_utf8(out.stderr).unwrap();
    let mut codes: Vec<&str> = printed
        .lines()
        .filter_map(|line| {
            let rest = line.strip_prefix("error[");
            let rest = rest.or_else(|| line.strip_prefix("warning["))?;
            rest.split(']').next()
        })
        .collect();
    codes.sort_unstable();
    codes.dedup();
    if out.status.success() && codes.is_empty() {
        "OK".to_string()
    } else if codes.is_empty() {
        printed
    } else {
        codes.join(" ")
    }
}

fn all(cases: &[(&str, &str, &str)]) {
    let wrong: Vec<String> = cases
        .iter()
        .filter_map(|(name, want, program)| {
            let got = check(name, program);
            (got != *want).then(|| format!("{name}: want {want}, got {got}"))
        })
        .collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// A function under `#[no_swallow]`.
fn strict(body: &str) -> String {
    format!("#[no_swallow]\nfn f(c: bool) {{ {body} }}")
}

/// A function under `#[no_alloc]`.
fn frugal(body: &str) -> String {
    format!("#[no_alloc]\nfn f(c: bool) {{ {body} }}")
}

#[test]
fn a_variable_gets_its_type_from_assignments() {
    let discard = "let _ = v;";
    all(&[
        (
            "late",
            "E0408",
            &strict(&format!("let v; v = save(); {discard}")),
        ),
        (
            "late_none",
            "E0408",
            &strict("let mut v = None; v = Some(save()); let _ = v.unwrap();"),
        ),
        (
            "late_branches",
            "E0408",
            &strict(&format!(
                "let v; if c {{ v = save(); }} else {{ v = save(); }} {discard}"
            )),
        ),
        (
            "late_closure",
            "E0408",
            &strict(
                "let mut o = None; let mut set = || o = Some(save()); set(); let _ = o.unwrap();",
            ),
        ),
        (
            "late_macro",
            "E0408",
            &strict(&format!(
                "let v; macro_rules! put {{ () => {{ v = save(); }} }} put!(); {discard}"
            )),
        ),
        (
            "late_tuple",
            "OK",
            &frugal("let a; let b; (a, b) = (Calm, Greedy); a.grow(); let _x = b;"),
        ),
        ("late_pure", "OK", &frugal("let v; v = Calm; v.grow();")),
        (
            "late_allocates",
            "E0404",
            &frugal("let v; v = Greedy; v.grow();"),
        ),
        (
            "late_enum",
            "E0410",
            "#[no_wildcard_match]\nfn f() { let v; v = kind(); match v { Kind::One => {} other => {} } }",
        ),
        (
            "late_sealed",
            "E0412",
            "#[seal_fields(Bill::total)]\nmod s { pub struct Bill { pub total: u32 } pub fn make() -> Bill { Bill { total: 1 } } }\nfn f() { let v; v = s::make(); let _n = v.total; }",
        ),
    ]);
}

#[test]
fn assignments_that_do_not_determine_a_type_leave_it_unknown() {
    // An unknown receiver is judged by the name of the method: `grow` of `Greedy` allocates.
    all(&[
        (
            "two_types",
            "E0404",
            &frugal("let v; if c { v = Calm; } else { v = Greedy; } v.grow();"),
        ),
        (
            "then_unknown",
            "E0404",
            "#[no_alloc]\nfn f(g: impl Fn() -> Option<Calm>) { let mut v = None; v = Some(Calm); v = g(); if let Some(v) = v { v.grow(); } }",
        ),
        (
            "shadowed",
            "OK",
            &frugal("let v; v = Calm; { let v; v = Greedy; let _x = v; } v.grow();"),
        ),
        (
            "shadowing",
            "E0404",
            &frugal("let v; v = Calm; let _a = v; let v; v = Greedy; v.grow();"),
        ),
        // The value is coerced to the type of the first one, which is not known.
        (
            "coerced",
            "E0404",
            "#[no_alloc]\nfn f<'a>(g: impl Fn() -> &'a Calm) { let mut v = g(); v = &Calm; v.grow(); }",
        ),
    ]);
}

#[test]
fn the_values_of_breaks_give_a_type() {
    all(&[
        (
            "loop_value",
            "E0408",
            &strict("let v = loop { break save(); }; let _ = v;"),
        ),
        (
            "loop_label",
            "E0408",
            &strict(
                "let v = 'a: loop { loop { if c { break 'a save(); } break; } while c { break; } }; let _ = v;",
            ),
        ),
        (
            "block_label",
            "E0408",
            &strict("let v = 'a: { if c { break 'a save(); } panic!() }; let _ = v;"),
        ),
        (
            "inner_loop",
            "OK",
            &frugal("let v = loop { let _x = loop { break Greedy; }; break Calm; }; v.grow();"),
        ),
        (
            "inner_label",
            "OK",
            &frugal(
                "let v = 'a: loop { let _x = 'b: loop { break 'b Greedy; }; break 'a Calm; }; v.grow();",
            ),
        ),
        (
            "inside_for",
            "OK",
            &frugal("let v = loop { for _ in 0..3 { break; } break Calm; }; v.grow();"),
        ),
        (
            "break_none",
            "OK",
            &frugal(
                "let v = loop { if c { break None; } break Some(Calm); }; if let Some(v) = v { v.grow(); }",
            ),
        ),
        (
            "split_breaks",
            "E0404",
            &frugal("let v = loop { if c { break Calm; } break Greedy; }; v.grow();"),
        ),
        (
            "unknown_break",
            "E0404",
            "#[no_alloc]\nfn f<T>(c: bool, g: impl Fn() -> T) { let v = loop { if c { break Calm; } break g(); }; v.grow(); }",
        ),
    ]);
}

#[test]
fn fields_determine_type_arguments() {
    all(&[
        (
            "struct_literal",
            "E0408",
            &strict("let w = Wrap { inner: save() }; let _ = w.inner;"),
        ),
        (
            "tuple_struct",
            "E0408",
            &strict("let w = Pair(save()); let _ = w.0;"),
        ),
        (
            "tuple_variant",
            "E0408",
            &strict("match Maybe::Has(save()) { Maybe::Has(v) => { let _ = v; } _ => {} }"),
        ),
        (
            "struct_variant",
            "E0408",
            &strict(
                "match (Maybe::Rec { it: save() }) { Maybe::Rec { it } => { let _ = it; } _ => {} }",
            ),
        ),
        (
            "field_allocates",
            "E0404",
            &frugal("let w = Wrap { inner: Greedy }; w.inner.grow();"),
        ),
        // The check of linear values would not see that the field is moved out of `w`.
        (
            "linear_field_of_tuple_struct",
            "OK",
            "fn f() -> u32 with {} { let w = Pair(make()); spend(w.0) }",
        ),
        (
            "linear_field_through_vec",
            "OK",
            "fn f() -> u32 with {} { let w = vec![Wrap { inner: make() }].pop().unwrap(); spend(w.inner) }",
        ),
        (
            "linear_field_of_option_field",
            "OK",
            "fn f() -> u32 with {} { let w = Pair(Some(make())); w.0.map_or(0, spend) }",
        ),
        (
            "linear_destructured",
            "OK",
            "fn f() -> u32 with {} { let w = Pair(make()); let Pair(t) = w; spend(t) }",
        ),
        (
            "unknown_field",
            "OK",
            "#[no_swallow]\nfn f<U>(g: impl Fn() -> U) { let w = Wrap { inner: g() }; let _ = w.inner; }",
        ),
    ]);
}

#[test]
fn a_borrowed_capability_has_the_type_of_the_effect() {
    let effects = "#[effect] trait Time { fn now(&self) -> u64; }\n\
        struct Other; impl Other { fn now(&self) -> u64 with {} { vec![1].len() as u64 } }\n";
    let of = |body: &str| format!("{effects}#[no_alloc]\n{body}");
    all(&[
        (
            "borrowed_effect",
            "OK",
            &of("fn f() -> u64 with { Time } { let t = &Time; t.now() }"),
        ),
        (
            "borrowed_parameter",
            "OK",
            &of("fn f<S: Time>() -> u64 with { S } { let t = &S; t.now() }"),
        ),
        // A variable of the name of the effect is no capability.
        (
            "variable_of_the_name",
            "E0404",
            &of("fn f<T>(g: impl Fn() -> T) { let Time = g(); let t = &Time; t.now(); }"),
        ),
    ]);
}
