//! Integration tests for `#[no_wildcard_match]` (`E0410`) and
//! `#[allow_wildcard_match = "..."]` (`E0411` / `W0404`): reported and accepted matches,
//! module inheritance across files, the opt-out, and `emit-rust` attribute stripping.

use std::path::{Path, PathBuf};
use std::process::Command;

fn write_files(name: &str, files: &[(&str, &str)]) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("no_wildcard_match")
        .join(name);
    std::fs::create_dir_all(&dir).unwrap();
    for (rel, text) in files {
        std::fs::write(dir.join(rel), text).unwrap();
    }
    dir
}

fn write(name: &str, text: &str) -> PathBuf {
    write_files(name, &[("main.rsfx", text)])
}

fn rsfx(dir: &Path, args: &[&str]) -> (bool, String, String) {
    let mut full = vec!["--work-dir", "work"];
    full.extend_from_slice(args);
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(dir)
        .args(full)
        .output()
        .unwrap();
    (
        out.status.success(),
        String::from_utf8(out.stdout).unwrap(),
        String::from_utf8(out.stderr).unwrap(),
    )
}

/// The line of `src` marked with `// HIT <name>`.
fn marked_line(src: &str, name: &str) -> usize {
    let mark = format!("// HIT {name}");
    let at = src
        .lines()
        .position(|line| line.trim_end().ends_with(&mark));
    at.unwrap_or_else(|| panic!("no line marked `{mark}`")) + 1
}

/// Asserts that `stdout` has exactly one `E0410` for each of `hits` (function, hidden variants), at
/// the marked line of `src`.
fn assert_hits(stdout: &str, file: &str, src: &str, hits: &[(&str, &str)]) {
    for (name, hidden) in hits {
        let line = marked_line(src, name);
        let expected = format!(
            "error[E0410] {file}:{line}: function `{name}` is in a `#[no_wildcard_match]` scope and hides {hidden} behind a catch-all arm"
        );
        assert!(stdout.contains(&expected), "no `{expected}` in:\n{stdout}");
    }
    assert_eq!(
        stdout.matches("error[E0410]").count(),
        hits.len(),
        "{stdout}"
    );
}

#[test]
fn reports_catch_all_arms_that_hide_variants() {
    let src = r#"
enum Token { Ident, Number, Punct }
enum Value { Num(u8), Text, Nil }
struct Holder { tok: Token }

impl Token {
    #[no_wildcard_match]
    fn through_self(&self) -> u8 {
        match self {
            Self::Ident => 1,
            _ => 0, // HIT through_self
        }
    }
}

#[no_wildcard_match]
mod strict {
    use super::{Holder, Token, Value};

    pub fn issue_example(t: Token) -> u8 {
        match t {
            Token::Ident => 1,
            _ => 0, // HIT issue_example
        }
    }

    pub fn bare_name(t: Token) -> u8 {
        match t {
            Token::Ident => 1,
            other => { let _kept = other; 0 } // HIT bare_name
        }
    }

    pub fn bound_wild(t: Token) -> u8 {
        match t {
            Token::Number => 1,
            x @ _ => { let _kept = x; 0 } // HIT bound_wild
        }
    }

    pub fn or_wild(t: Token) -> u8 {
        match t {
            Token::Ident => 1,
            Token::Number | _ => 0, // HIT or_wild
        }
    }

    pub fn all_written(t: Token) -> u8 {
        match t {
            Token::Ident | Token::Number => 1,
            Token::Punct => 2,
            _ => 0, // HIT all_written
        }
    }

    pub fn guarded_does_not_cover(t: Token, flag: bool) -> u8 {
        match t {
            Token::Ident => 1,
            Token::Number if flag => 2,
            _ => 0, // HIT guarded_does_not_cover
        }
    }

    pub fn part_of_a_payload_does_not_cover(v: Value) -> u8 {
        match v {
            Value::Num(0) => 1,
            Value::Text => 2,
            _ => 0, // HIT part_of_a_payload_does_not_cover
        }
    }

    pub fn in_a_tuple(t: Token, flag: bool) -> u8 {
        match (t, flag) {
            (Token::Ident, true) => 1,
            _ => 0, // HIT in_a_tuple
        }
    }

    pub fn in_an_option(t: Option<Token>) -> u8 {
        match t {
            Some(Token::Ident) => 1,
            _ => 0, // HIT in_an_option
        }
    }

    pub fn in_a_struct_field(h: Holder) -> u8 {
        match h {
            Holder { tok: Token::Ident } => 1,
            _ => 0, // HIT in_a_struct_field
        }
    }

    pub fn imported_variant(t: Token) -> u8 {
        use super::Token::*;
        match t {
            Ident => 1,
            _ => 0, // HIT imported_variant
        }
    }

    pub fn inside_a_closure(t: Token) -> u8 {
        let code = |tok: Token| match tok {
            Token::Ident => 1,
            _ => 0, // HIT inside_a_closure
        };
        code(t)
    }

    pub fn unreachable_body(t: Token) -> u8 {
        match t {
            Token::Ident => 1,
            _ => unreachable!(), // HIT unreachable_body
        }
    }

    pub mod nested {
        use super::super::Token;

        pub fn inherited(t: Token) -> u8 {
            match t {
                Token::Punct => 1,
                _ => 0, // HIT inherited
            }
        }
    }
}

fn main() {}
"#;
    let dir = write("reports", src);
    let (ok, stdout, _) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(!ok, "{stdout}");
    let number_punct = "`Token::Number`, `Token::Punct`";
    assert_hits(
        &stdout,
        "main.rsfx",
        src,
        &[
            ("through_self", number_punct),
            ("issue_example", number_punct),
            ("bare_name", number_punct),
            ("bound_wild", "`Token::Ident`, `Token::Punct`"),
            ("or_wild", "`Token::Punct`"),
            ("all_written", "any variant added to `Token` later"),
            ("guarded_does_not_cover", number_punct),
            (
                "part_of_a_payload_does_not_cover",
                "`Value::Num`, `Value::Nil`",
            ),
            ("in_a_tuple", "variants of `Token`"),
            ("in_an_option", "variants of `Token`"),
            ("in_a_struct_field", "variants of `Token`"),
            ("imported_variant", number_punct),
            ("inside_a_closure", number_punct),
            ("unreachable_body", number_punct),
            ("inherited", "`Token::Ident`, `Token::Number`"),
        ],
    );
}

#[test]
fn inherits_into_an_external_mod_file() {
    let sub = r#"
use super::Token;

pub fn in_sub(t: Token) -> u8 {
    match t {
        Token::Ident => 1,
        _ => 0, // HIT in_sub
    }
}
"#;
    let dir = write_files(
        "multi_file",
        &[
            (
                "main.rsfx",
                r#"
enum Token { Ident, Number }

#[no_wildcard_match]
mod sub;

fn main() {}
"#,
            ),
            ("sub.rsfx", sub),
        ],
    );
    let (ok, stdout, _) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(!ok, "{stdout}");
    assert_hits(&stdout, "sub.rsfx", sub, &[("in_sub", "`Token::Number`")]);
}

#[test]
fn accepts_matches_that_hide_no_variant_of_a_local_enum() {
    let src = r#"
enum Token { Ident, Number, Punct }

const ZERO: u8 = 0;

fn out_of_scope(t: Token) -> u8 {
    match t {
        Token::Ident => 1,
        _ => 0,
    }
}

#[no_wildcard_match]
mod strict {
    use super::{Token, ZERO};

    pub fn guarded(t: Token, flag: bool) -> u8 {
        match t {
            Token::Ident => 1,
            _ if flag => 2,
            Token::Number | Token::Punct => 3,
        }
    }

    pub fn catch_all_alone(t: Token) -> u8 {
        match t {
            _ => 0,
        }
    }

    pub fn integer(n: u8) -> u8 {
        match n {
            0 => 1,
            _ => 0,
        }
    }

    pub fn text(s: &str) -> u8 {
        match s {
            "a" => 1,
            other => { let _kept = other; 0 }
        }
    }

    pub fn constant(n: u8) -> u8 {
        match n {
            ZERO => 1,
            _ => 0,
        }
    }

    pub fn slice_length(s: &[u8]) -> u8 {
        match s {
            [first, ..] => *first,
            _ => 0,
        }
    }

    pub fn variant_in_a_slice(s: &[Token]) -> u8 {
        match s {
            [Token::Ident, ..] => 1,
            _ => 0,
        }
    }

    pub fn external_enum(k: std::io::ErrorKind) -> u8 {
        match k {
            std::io::ErrorKind::NotFound => 1,
            _ => 0,
        }
    }

    pub fn inside_an_external_enum(b: std::ops::Bound<Token>) -> u8 {
        match b {
            std::ops::Bound::Included(Token::Ident) => 1,
            _ => 0,
        }
    }

    pub fn option_alone(n: Option<u8>) -> u8 {
        match n {
            Some(n) => n,
            _ => 0,
        }
    }

    pub fn result_alone(n: Result<u8, u8>) -> u8 {
        match n {
            Ok(n) => n,
            _ => 0,
        }
    }
}

fn main() {}
"#;
    let dir = write("accepts", src);
    let (ok, stdout, _) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(ok && stdout == "OK\n", "{stdout}");
}

#[test]
fn opt_out_is_checked_and_reported_at_its_line() {
    let src = r#"
enum Token { Ident, Number }

#[no_wildcard_match]
mod strict {
    use super::Token;

    #[allow_wildcard_match = "only identifiers count"]
    pub fn exempt(t: Token) -> u8 { match t { Token::Ident => 1, _ => 0 } }

    #[allow_wildcard_match = " "] // HIT empty
    pub fn empty(t: Token) -> u8 { match t { Token::Ident => 1, _ => 0 } } // HIT empty_match

    #[allow_wildcard_match] // HIT malformed
    pub fn malformed(t: Token) -> u8 { match t { Token::Ident => 1, _ => 0 } } // HIT malformed_match

    #[allow_wildcard_match = "one"]
    #[allow_wildcard_match = "two"] // HIT duplicate
    pub fn duplicate(t: Token) -> u8 { match t { Token::Ident => 1, _ => 0 } }

    #[allow_wildcard_match = "stale"] // HIT unused
    pub fn unused(t: Token) -> u8 { match t { Token::Ident => 1, Token::Number => 0 } }
}

#[allow_wildcard_match = "stale"] // HIT outside
fn outside(t: Token) -> u8 { match t { Token::Ident => 1, _ => 0 } }

fn main() {}
"#;
    let dir = write("opt_out", src);
    let (ok, stdout, _) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(!ok, "{stdout}");
    let line_of = |name: &str| marked_line(src, name);
    for expected in [
        format!(
            "error[E0411] main.rsfx:{}: `#[allow_wildcard_match]` on function `empty` requires a non-empty reason string",
            line_of("empty")
        ),
        format!(
            "error[E0411] main.rsfx:{}: malformed `#[allow_wildcard_match]` on function `malformed`",
            line_of("malformed")
        ),
        format!(
            "warning[W0404] main.rsfx:{}: duplicate `#[allow_wildcard_match]` on function `duplicate`",
            line_of("duplicate")
        ),
        format!(
            "warning[W0404] main.rsfx:{}: unnecessary `#[allow_wildcard_match]` on function `unused`: body contains no match that hides variants behind a catch-all arm",
            line_of("unused")
        ),
        format!(
            "warning[W0404] main.rsfx:{}: unnecessary `#[allow_wildcard_match]` on function `outside`: not in a `#[no_wildcard_match]` scope",
            line_of("outside")
        ),
        format!(
            "error[E0410] main.rsfx:{}: function `empty`",
            line_of("empty_match")
        ),
        format!(
            "error[E0410] main.rsfx:{}: function `malformed`",
            line_of("malformed_match")
        ),
    ] {
        assert!(stdout.contains(&expected), "no `{expected}` in:\n{stdout}");
    }
    assert_eq!(stdout.matches("E0410").count(), 2, "{stdout}");
    assert_eq!(stdout.matches("E0411").count(), 2, "{stdout}");
    assert_eq!(stdout.matches("W0404").count(), 3, "{stdout}");
}

#[test]
fn opt_out_is_checked_in_a_program_without_no_wildcard_match() {
    let src = r#"
#[allow_wildcard_match = "stale"]
fn f() -> u8 { 0 }

fn main() {}
"#;
    let dir = write("opt_out_no_mark", src);
    let (ok, stdout, _) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(ok, "{stdout}");
    assert!(
        stdout.contains(
            "warning[W0404] main.rsfx:2: unnecessary `#[allow_wildcard_match]` on function `f`: not in a `#[no_wildcard_match]` scope"
        ),
        "{stdout}"
    );
}

#[test]
fn emit_strips_the_attributes() {
    let src = r#"
enum Token { Ident, Number }

#[no_wildcard_match]
mod strict {
    use super::Token;

    #[allow_wildcard_match = "only identifiers count"]
    pub fn is_ident(t: Token) -> u8 { match t { Token::Ident => 1, _ => 0 } }
}

#[no_wildcard_match]
fn code(t: Token) -> u8
    ensures result < 2
{
    match t { Token::Ident => 1, Token::Number => 0 }
}

fn main() {
    let _a = strict::is_ident(Token::Ident);
    let _b = code(Token::Number);
}
"#;
    let dir = write("emit", src);
    let (ok, stdout, _) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(ok && stdout == "OK\n", "{stdout}");
    let (ok, emitted, stderr) = rsfx(&dir, &["emit-rust", "main.rsfx"]);
    assert!(ok && stderr.is_empty(), "{stderr}");
    assert!(emitted.contains("fn is_ident"), "{emitted}");
    assert!(!emitted.contains("wildcard_match"), "{emitted}");
}

#[test]
fn enum_is_inferred_from_the_scrutinee_type_alone() {
    let src = r#"
enum Token { Ident, Number }
struct Holder { tok: Token }

impl Token {
    fn code(&self) -> u8 { 1 }
}

fn made() -> Token { Token::Ident }

#[no_wildcard_match]
mod strict {
    use super::{Holder, Token, made};

    pub fn by_param(t: Token) -> u8 {
        match t {
            x if x.code() == 1 => 1,
            _ => 0, // HIT by_param
        }
    }

    pub fn by_field(h: &Holder) -> u8 {
        match &h.tok {
            x if x.code() == 1 => 1,
            _ => 0, // HIT by_field
        }
    }

    pub fn by_return() -> u8 {
        match made() {
            x if x.code() == 1 => 1,
            _ => 0, // HIT by_return
        }
    }
}

fn main() {}
"#;
    let dir = write("by_type", src);
    let (_, stdout, _) = rsfx(&dir, &["check", "main.rsfx"]);
    let both = "`Token::Ident`, `Token::Number`";
    let hits = [("by_param", both), ("by_field", both), ("by_return", both)];
    assert_hits(&stdout, "main.rsfx", src, &hits);
}

#[test]
fn finds_variants_in_nested_patterns() {
    let src = r#"
enum Token { Ident, Number }
enum Value { Held(Token), Text { a: u8, b: u8 } }

#[no_wildcard_match]
mod strict {
    use super::{Token, Value};

    pub fn behind_a_reference(t: Option<&Token>) -> u8 {
        match t {
            Some(&Token::Ident) => 1,
            _ => 0, // HIT behind_a_reference
        }
    }

    pub fn in_an_or(t: Option<Token>) -> u8 {
        match t {
            Some(Token::Ident | Token::Number) => 1,
            _ => 0, // HIT in_an_or
        }
    }

    pub fn under_a_name(t: Option<Token>) -> u8 {
        match t {
            Some(x @ Token::Ident) => { let _kept = x; 1 }
            _ => 0, // HIT under_a_name
        }
    }

    pub fn in_an_err(t: Result<u8, Token>) -> u8 {
        match t {
            Err(Token::Ident) => 1,
            _ => 0, // HIT in_an_err
        }
    }

    pub fn in_an_ok(t: Result<Token, u8>) -> u8 {
        match t {
            Ok(Token::Ident) => 1,
            _ => 0, // HIT in_an_ok
        }
    }

    pub fn in_a_payload(v: Value, n: u8) -> u8 {
        match (v, n) {
            (Value::Held(Token::Ident), 0) => 1,
            _ => 0, // HIT in_a_payload
        }
    }

    pub fn part_of_named_fields_does_not_cover(v: Value) -> u8 {
        match v {
            Value::Held(_) => 1,
            Value::Text { a: 0, .. } => 2,
            _ => 0, // HIT part_of_named_fields_does_not_cover
        }
    }
}

fn main() {}
"#;
    let dir = write("looked_into", src);
    let (_, stdout, _) = rsfx(&dir, &["check", "main.rsfx"]);
    let token = "variants of `Token`";
    assert_hits(
        &stdout,
        "main.rsfx",
        src,
        &[
            ("behind_a_reference", token),
            ("in_an_or", token),
            ("under_a_name", token),
            ("in_an_err", token),
            ("in_an_ok", token),
            ("in_a_payload", "variants of `Token`, `Value`"),
            ("part_of_named_fields_does_not_cover", "`Value::Text`"),
        ],
    );
}

#[test]
fn lowercase_variant_is_not_a_catch_all() {
    let src = r#"
#[allow(non_camel_case_types)]
enum Low { red, green, blue }

#[no_wildcard_match]
mod strict {
    use super::Low::{self, *};

    pub fn all_written(l: Low) -> u8 {
        match l {
            red => 1,
            green | blue => 0,
        }
    }

    pub fn in_a_tuple(l: Low, m: Low) -> u8 {
        match (l, m) {
            (red, red) => 1,
            (red, green | blue) => 2,
            (green | blue, red | green | blue) => 0,
        }
    }

    pub fn hides(l: Low) -> u8 {
        match l {
            red => 1,
            green | _ => 0, // HIT hides
        }
    }
}

fn main() {}
"#;
    let dir = write("small_letters", src);
    let (_, stdout, _) = rsfx(&dir, &["check", "main.rsfx"]);
    assert_hits(&stdout, "main.rsfx", src, &[("hides", "`Low::blue`")]);
}

/// Checks `src` and asserts its hits, as [`assert_hits`] does, and that it has no warning.
fn check(name: &str, src: &str, hits: &[(&str, &str)]) {
    let src = format!("{src}\nfn main() {{}}\n");
    let dir = write(name, &src);
    let (ok, stdout, _) = rsfx(&dir, &["check", "main.rsfx"]);
    assert_hits(&stdout, "main.rsfx", &src, hits);
    assert_eq!(ok, hits.is_empty(), "{stdout}");
    assert!(!stdout.contains("warning["), "{stdout}");
}

#[test]
fn an_enum_of_a_body_is_checked() {
    let src = r#"
pub enum E { A, B, C }

#[no_wildcard_match]
mod strict {
    use super::E;

    pub fn of_the_same_name(n: u32) -> u32 {
        enum E { A, X }
        let e = if n > 1 { E::A } else { E::X };
        match e {
            E::A => 1,
            _ => 2, // HIT of_the_same_name
        }
    }

    pub fn in_declaration_order(n: u32) -> u32 {
        enum K { Zed, Mid, Low, Alpha }
        let k = if n > 1 { K::Zed } else { K::Mid };
        match k {
            K::Mid => 1,
            _ => 2, // HIT in_declaration_order
        }
    }

    pub fn by_a_glob(n: u32) -> u32 {
        enum K { A, X }
        use K::*;
        let k = if n > 1 { A } else { X };
        match k {
            A => 1,
            _ => 2, // HIT by_a_glob
        }
    }

    pub fn by_self(n: u32) -> u32 {
        enum K { A, X }
        impl K {
            fn g(&self) -> u32 {
                match self {
                    Self::A => 1,
                    _ => 2, // HIT by_self
                }
            }
        }
        (if n > 1 { K::A } else { K::X }).g()
    }

    pub fn by_the_type_alone(n: u32) -> u32 {
        enum K { A, X }
        fn g(k: K) -> u32 {
            match k {
                _ if false => 1,
                _ => 2, // HIT by_the_type_alone
            }
        }
        g(if n > 1 { K::A } else { K::X })
    }

    pub fn declared_in_the_scrutinee() -> u32 {
        match { enum K { A, X } K::A } {
            _ if false => 1,
            _ => 2, // HIT declared_in_the_scrutinee
        }
    }

    pub fn in_a_mod(n: u32) -> u32 {
        mod inner {
            pub enum E { A, Y }
            pub fn g(e: E) -> u32 {
                match e {
                    E::A => 1,
                    _ => 2, // HIT in_a_mod
                }
            }
        }
        inner::g(if n > 1 { inner::E::A } else { inner::E::Y })
    }

    pub fn of_two_blocks(n: u32) -> u32 {
        { enum K { A, B } let _ = [K::A, K::B]; }
        enum K { A, X }
        let k = if n > 1 { K::A } else { K::X };
        match k {
            K::A => 1,
            _ => 2, // HIT of_two_blocks
        }
    }

    pub fn in_a_struct_of_the_body(e: E) -> u32 {
        struct Holder { e: E }
        match (Holder { e }) {
            Holder { e: E::A } => 1,
            _ => 2, // HIT in_a_struct_of_the_body
        }
    }

    pub fn all_listed(n: u32) -> u32 {
        enum E { A, X }
        let e = if n > 1 { E::A } else { E::X };
        match e { E::A => 1, E::X => 2 }
    }

    #[allow_wildcard_match = "a default"]
    pub fn exempt(n: u32) -> u32 {
        enum K { A, X }
        let k = if n > 1 { K::A } else { K::X };
        match k { K::A => 1, _ => 2 }
    }
}
"#;
    let hits = [
        ("of_the_same_name", "`E::X`"),
        ("in_declaration_order", "`K::Zed`, `K::Low`, `K::Alpha`"),
        ("by_a_glob", "`K::X`"),
        ("by_self", "`K::X`"),
        ("by_the_type_alone", "`K::A`, `K::X`"),
        ("declared_in_the_scrutinee", "`K::A`, `K::X`"),
        ("in_a_mod", "`E::Y`"),
        ("of_two_blocks", "`K::X`"),
        ("in_a_struct_of_the_body", "variants of `E`"),
    ];
    check("of_a_body", src, &hits);
}

#[test]
fn an_enum_is_told_by_its_declaration() {
    let src = r#"
mod own {
    pub enum Ordering { Less, More }
    pub enum E { P, Q }
}
mod a {
    pub enum E { A, B }
    pub struct Holder { pub e: E, pub o: std::cmp::Ordering }
}
mod b {
    pub enum E { A, X }
    pub struct Holder { pub e: E, pub o: std::cmp::Ordering }
}
type Alias = a::E;
const FIRST: a::E = a::E::A;

#[no_wildcard_match]
mod strict {
    use super::{Alias, FIRST, a, b, own};
    use super::a::E;
    use super::own::E::P;
    use super::own::Ordering;

    pub fn use_in_another_block(e: E) -> u32 {
        { use super::b::E; let _ = [E::A, E::X]; }
        match e {
            E::A => 1,
            _ => 2, // HIT use_in_another_block
        }
    }

    pub fn of_another_module(e: own::E) -> u32 {
        match e {
            own::E::P => 1,
            _ => 2, // HIT of_another_module
        }
    }

    pub fn by_an_alias(e: Alias) -> u32 {
        match e {
            Alias::A => 1,
            _ => 2, // HIT by_an_alias
        }
    }

    pub fn by_an_alias_of_the_body(e: b::E) -> u32 {
        type T = b::E;
        match e {
            T::A => 1,
            _ => 2, // HIT by_an_alias_of_the_body
        }
    }

    pub fn by_an_enclosing_use(e: b::E) -> u32 {
        use super::b::E;
        {
            match e {
                E::A => 1,
                _ => 2, // HIT by_an_enclosing_use
            }
        }
    }

    pub fn of_another_crate(n: u32, own: Ordering) -> u32 {
        use std::cmp::Ordering;
        let _ = own;
        match n.cmp(&1) { Ordering::Less => 1, _ => 2 }
    }

    pub fn of_another_crate_renamed(n: u32) -> u32 {
        use std::cmp::Ordering as E;
        match n.cmp(&1) { E::Less => 1, _ => 2 }
    }

    pub fn a_const_of_the_body(n: u32) -> u32 {
        const P: u32 = 1;
        match n { P => 1, _ => 2 }
    }

    // Nothing that `rsfx` reads imports `X`, as if a macro of another crate made the `use`.
    pub fn by_a_name_of_the_type(e: b::E) -> u32 {
        match e {
            X => 1,
            _ => 2, // HIT by_a_name_of_the_type
        }
    }

    // Two structs are named `Holder`: the type of a field is that of the one in `a`.
    pub fn of_a_name_shown_by_a_pattern(h: a::Holder) -> u32 {
        match h.e {
            a::E::A => 1,
            _ => 2, // HIT of_a_name_shown_by_a_pattern
        }
    }

    pub fn of_a_name_alone(h: a::Holder) -> u32 {
        match h.e {
            _ if false => 1,
            _ => 2, // HIT of_a_name_alone
        }
    }

    pub fn of_a_name_with_a_const(h: a::Holder) -> u32 {
        match h.e {
            FIRST => 1,
            _ => 2, // HIT of_a_name_with_a_const
        }
    }

    pub fn of_a_name_of_another_crate(h: a::Holder) -> u32 {
        match h.o { std::cmp::Ordering::Less => 1, _ => 2 }
    }
}
"#;
    let hits = [
        ("use_in_another_block", "`E::B`"),
        ("of_another_module", "`E::Q`"),
        ("by_an_alias", "`E::B`"),
        ("by_an_alias_of_the_body", "`E::X`"),
        ("by_an_enclosing_use", "`E::X`"),
        ("by_a_name_of_the_type", "`E::A`"),
        ("of_a_name_shown_by_a_pattern", "`E::B`"),
        ("of_a_name_alone", "`E::A`, `E::B`"),
        ("of_a_name_with_a_const", "`E::A`, `E::B`"),
    ];
    check("by_declaration", src, &hits);
}

/// `Self` in a trait of a body is any type that implements it, not the type of the `impl` around.
/// `rustc` rejects such a pattern, with its own message.
#[test]
fn self_in_a_trait_of_a_body_is_not_the_outer_one() {
    let src = r#"
pub enum E { A, B }
impl E {
    #[no_wildcard_match]
    pub fn f(&self) {
        trait G {
            const A: u32;
            fn g(n: u32) -> u32 { match n { Self::A => 1, _ => 2 } }
        }
    }
}

fn main() {}
"#;
    let dir = write("self_of_a_trait", src);
    let (_, stdout, _) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(stdout.contains("error[E0158]"), "{stdout}");
    assert_hits(&stdout, "main.rsfx", src, &[]);
}

/// The code of a macro is reported on the line of the call, and that of an argument on its own line,
/// once.
#[test]
fn the_code_of_a_macro_call_is_checked_where_it_is_called() {
    let src = r#"
pub enum Kind { A, B }

macro_rules! number { ($k:expr) => { match $k { Kind::A => 1, _ => 2 } }; }
macro_rules! through { ($k:expr) => { number!($k) + 1 }; }
macro_rules! twice { ($e:expr) => { $e + $e }; }
macro_rules! with_arm { ($k:expr, $p:pat) => { match $k { Kind::A => 1, $p => 2 } }; }
macro_rules! declare { () => { enum Own { X, Y } }; }

#[no_wildcard_match]
fn count(k: Kind) -> u32 {
    number!(k) // HIT count
}

#[no_wildcard_match]
fn nested(k: Kind) -> u32 {
    through!(k) // HIT nested
}

impl Kind {
    #[no_wildcard_match]
    fn method(self) -> u32 {
        number!(self) // HIT method
    }
}

#[no_wildcard_match]
mod strict {
    use super::Kind;

    pub trait Counts {
        fn provided(&self, k: Kind) -> u32 {
            number!(k) // HIT provided
        }
    }
}

#[no_wildcard_match]
fn argument(k: &Kind) -> u32 {
    twice!(match k {
        Kind::A => 1,
        _ => 2, // HIT argument
    })
}

#[no_wildcard_match]
fn arm(k: Kind) -> u32 {
    with_arm!(
        k,
        _ // HIT arm
    )
}

#[no_wildcard_match]
fn declared() -> u32 {
    declare!();
    match Own::X {
        Own::X => 1,
        _ => 2, // HIT declared
    }
}

#[no_wildcard_match]
#[allow_wildcard_match = "every other kind counts as two"]
fn allowed(k: Kind) -> u32 {
    number!(k)
}
"#;
    let hits = [
        ("count", "`Kind::B`"),
        ("nested", "`Kind::B`"),
        ("method", "`Kind::B`"),
        ("provided", "`Kind::B`"),
        ("argument", "`Kind::B`"),
        ("arm", "`Kind::B`"),
        ("declared", "`Own::Y`"),
    ];
    check("macro_calls", src, &hits);
    let dir = write("macro_calls", &format!("{src}\nfn main() {{}}\n"));
    let (_, stdout, _) = rsfx(&dir, &["check", "main.rsfx"]);
    for (name, by) in [
        ("count", Some("number")),
        ("nested", Some("through")),
        ("method", Some("number")),
        ("provided", Some("number")),
        ("argument", None),
        ("arm", None),
        ("declared", None),
    ] {
        let of = format!("function `{name}`");
        let line = stdout.lines().find(|line| line.contains(&of)).unwrap();
        let by = by.map(|by| format!(" (in the expansion of `{by}!`)"));
        assert_eq!(line.contains("in the expansion of"), by.is_some(), "{line}");
        assert!(line.ends_with(&by.unwrap_or_default()), "{line}");
    }
}

/// No arm names a variant, so only the type of what the call returns shows that the `match` is on
/// an enum. The calls combine the way of the call, the `impl` that it leads to, and whether the type
/// of the receiver is known: `black_box` hides it. `Behind::behind(&x)` and `T::behind(&x)` of an
/// `Outer` are errors of `rustc`.
#[test]
fn the_type_that_a_call_returns_follows_from_what_it_leads_to() {
    let src = r#"
pub enum Kind { A, B }

pub struct Plain;
pub struct Inherits;
pub struct Blanketed;
pub struct Marked;
pub struct Held;
pub struct Inner;
pub struct Outer(Inner);

impl std::ops::Deref for Outer {
    type Target = Inner;
    fn deref(&self) -> &Inner { &self.0 }
}

pub trait Direct { fn direct(&self) -> Kind; }
impl Direct for Plain { fn direct(&self) -> Kind { Kind::A } }

pub trait Defaulted { fn defaulted(&self) -> Kind { Kind::A } }
impl Defaulted for Inherits {}

pub trait Blanket { fn blanket(&self) -> Kind; }
impl<T> Blanket for T { fn blanket(&self) -> Kind { Kind::A } }

pub trait Marker {}
impl Marker for Marked {}
impl Marker for u32 {}

pub trait Bounded { fn bounded(&self) -> Kind; }
impl<T: Marker> Bounded for T { fn bounded(&self) -> Kind { Kind::A } }

pub trait Added { fn added(&self) -> Kind; }
impl Added for Option<Held> { fn added(&self) -> Kind { Kind::A } }

pub trait Behind { fn behind(&self) -> Kind; }
impl Behind for Inner { fn behind(&self) -> Kind { Kind::A } }

#[no_wildcard_match]
mod strict {
    use super::{Added, Behind, Blanket, Blanketed, Bounded, Defaulted, Direct};
    use super::{Held, Inherits, Inner, Marked, Outer, Plain};

    // The type of the receiver is known.
    pub fn method_direct(x: Plain, f: bool) -> u8 { match x.direct() { _ if f => 1, _ => 2 } } // HIT method_direct
    pub fn path_direct(x: Plain, f: bool) -> u8 { match Direct::direct(&x) { _ if f => 1, _ => 2 } } // HIT path_direct
    pub fn qualified_direct(x: Plain, f: bool) -> u8 { match <Plain as Direct>::direct(&x) { _ if f => 1, _ => 2 } } // HIT qualified_direct
    pub fn bound_direct<T: Direct>(x: T, f: bool) -> u8 { match T::direct(&x) { _ if f => 1, _ => 2 } } // HIT bound_direct

    pub fn method_defaulted(x: Inherits, f: bool) -> u8 { match x.defaulted() { _ if f => 1, _ => 2 } } // HIT method_defaulted
    pub fn path_defaulted(x: Inherits, f: bool) -> u8 { match Defaulted::defaulted(&x) { _ if f => 1, _ => 2 } } // HIT path_defaulted
    pub fn qualified_defaulted(x: Inherits, f: bool) -> u8 { match <Inherits as Defaulted>::defaulted(&x) { _ if f => 1, _ => 2 } } // HIT qualified_defaulted
    pub fn bound_defaulted<T: Defaulted>(x: T, f: bool) -> u8 { match T::defaulted(&x) { _ if f => 1, _ => 2 } } // HIT bound_defaulted

    pub fn method_blanket(x: Blanketed, f: bool) -> u8 { match x.blanket() { _ if f => 1, _ => 2 } } // HIT method_blanket
    pub fn path_blanket(x: Blanketed, f: bool) -> u8 { match Blanket::blanket(&x) { _ if f => 1, _ => 2 } } // HIT path_blanket
    pub fn qualified_blanket(x: Blanketed, f: bool) -> u8 { match <Blanketed as Blanket>::blanket(&x) { _ if f => 1, _ => 2 } } // HIT qualified_blanket
    pub fn bound_blanket<T: Blanket>(x: T, f: bool) -> u8 { match T::blanket(&x) { _ if f => 1, _ => 2 } } // HIT bound_blanket

    pub fn method_bounded(x: Marked, f: bool) -> u8 { match x.bounded() { _ if f => 1, _ => 2 } } // HIT method_bounded
    pub fn path_bounded(x: Marked, f: bool) -> u8 { match Bounded::bounded(&x) { _ if f => 1, _ => 2 } } // HIT path_bounded
    pub fn qualified_bounded(x: Marked, f: bool) -> u8 { match <Marked as Bounded>::bounded(&x) { _ if f => 1, _ => 2 } } // HIT qualified_bounded
    pub fn bound_bounded<T: Bounded>(x: T, f: bool) -> u8 { match T::bounded(&x) { _ if f => 1, _ => 2 } } // HIT bound_bounded

    pub fn method_added(x: Option<Held>, f: bool) -> u8 { match x.added() { _ if f => 1, _ => 2 } } // HIT method_added
    pub fn path_added(x: Option<Held>, f: bool) -> u8 { match Added::added(&x) { _ if f => 1, _ => 2 } } // HIT path_added
    pub fn qualified_added(x: Option<Held>, f: bool) -> u8 { match <Option<Held> as Added>::added(&x) { _ if f => 1, _ => 2 } } // HIT qualified_added
    pub fn bound_added<T: Added>(x: T, f: bool) -> u8 { match T::added(&x) { _ if f => 1, _ => 2 } } // HIT bound_added

    pub fn method_behind(x: Outer, f: bool) -> u8 { match x.behind() { _ if f => 1, _ => 2 } } // HIT method_behind
    pub fn qualified_behind(x: Outer, f: bool) -> u8 { match <Inner as Behind>::behind(&x) { _ if f => 1, _ => 2 } } // HIT qualified_behind

    // The bound of the `impl` is not one that `rsfx` knows `u32` to satisfy.
    pub fn path_bounded_unsure(f: bool) -> u8 { match Bounded::bounded(&7u32) { _ if f => 1, _ => 2 } } // HIT path_bounded_unsure
    pub fn method_bounded_unsure(f: bool) -> u8 { match 7u32.bounded() { _ if f => 1, _ => 2 } }

    // The type of the receiver is not known: a method call does not tell what it leads to.
    pub fn unknown_method_direct(x: Plain, f: bool) -> u8 { let x = std::hint::black_box(x); match x.direct() { _ if f => 1, _ => 2 } }
    pub fn unknown_method_defaulted(x: Inherits, f: bool) -> u8 { let x = std::hint::black_box(x); match x.defaulted() { _ if f => 1, _ => 2 } }
    pub fn unknown_method_blanket(x: Blanketed, f: bool) -> u8 { let x = std::hint::black_box(x); match x.blanket() { _ if f => 1, _ => 2 } }
    pub fn unknown_method_bounded(x: Marked, f: bool) -> u8 { let x = std::hint::black_box(x); match x.bounded() { _ if f => 1, _ => 2 } }
    pub fn unknown_method_added(x: Option<Held>, f: bool) -> u8 { let x = std::hint::black_box(x); match x.added() { _ if f => 1, _ => 2 } }
    pub fn unknown_method_behind(x: Outer, f: bool) -> u8 { let x = std::hint::black_box(x); match x.behind() { _ if f => 1, _ => 2 } }

    // A path through a trait of the program does.
    pub fn unknown_path_direct(x: Plain, f: bool) -> u8 { let x = std::hint::black_box(x); match Direct::direct(&x) { _ if f => 1, _ => 2 } } // HIT unknown_path_direct
    pub fn unknown_path_defaulted(x: Inherits, f: bool) -> u8 { let x = std::hint::black_box(x); match Defaulted::defaulted(&x) { _ if f => 1, _ => 2 } } // HIT unknown_path_defaulted
    pub fn unknown_path_blanket(x: Blanketed, f: bool) -> u8 { let x = std::hint::black_box(x); match Blanket::blanket(&x) { _ if f => 1, _ => 2 } } // HIT unknown_path_blanket
    pub fn unknown_path_bounded(x: Marked, f: bool) -> u8 { let x = std::hint::black_box(x); match Bounded::bounded(&x) { _ if f => 1, _ => 2 } } // HIT unknown_path_bounded
    pub fn unknown_path_added(x: Option<Held>, f: bool) -> u8 { let x = std::hint::black_box(x); match Added::added(&x) { _ if f => 1, _ => 2 } } // HIT unknown_path_added
    pub fn unknown_path_behind(x: Inner, f: bool) -> u8 { let x = std::hint::black_box(x); match Behind::behind(&x) { _ if f => 1, _ => 2 } } // HIT unknown_path_behind

    pub fn unknown_qualified_direct(x: Plain, f: bool) -> u8 { let x = std::hint::black_box(x); match <Plain as Direct>::direct(&x) { _ if f => 1, _ => 2 } } // HIT unknown_qualified_direct
    pub fn unknown_qualified_defaulted(x: Inherits, f: bool) -> u8 { let x = std::hint::black_box(x); match <Inherits as Defaulted>::defaulted(&x) { _ if f => 1, _ => 2 } } // HIT unknown_qualified_defaulted
    pub fn unknown_qualified_blanket(x: Blanketed, f: bool) -> u8 { let x = std::hint::black_box(x); match <Blanketed as Blanket>::blanket(&x) { _ if f => 1, _ => 2 } } // HIT unknown_qualified_blanket
    pub fn unknown_qualified_bounded(x: Marked, f: bool) -> u8 { let x = std::hint::black_box(x); match <Marked as Bounded>::bounded(&x) { _ if f => 1, _ => 2 } } // HIT unknown_qualified_bounded
    pub fn unknown_qualified_added(x: Option<Held>, f: bool) -> u8 { let x = std::hint::black_box(x); match <Option<Held> as Added>::added(&x) { _ if f => 1, _ => 2 } } // HIT unknown_qualified_added
    pub fn unknown_qualified_behind(x: Outer, f: bool) -> u8 { let x = std::hint::black_box(x); match <Inner as Behind>::behind(&x) { _ if f => 1, _ => 2 } } // HIT unknown_qualified_behind

    pub fn unknown_bound_direct<T: Direct>(x: T, f: bool) -> u8 { let x = std::hint::black_box(x); match T::direct(&x) { _ if f => 1, _ => 2 } } // HIT unknown_bound_direct
    pub fn unknown_bound_defaulted<T: Defaulted>(x: T, f: bool) -> u8 { let x = std::hint::black_box(x); match T::defaulted(&x) { _ if f => 1, _ => 2 } } // HIT unknown_bound_defaulted
    pub fn unknown_bound_blanket<T: Blanket>(x: T, f: bool) -> u8 { let x = std::hint::black_box(x); match T::blanket(&x) { _ if f => 1, _ => 2 } } // HIT unknown_bound_blanket
    pub fn unknown_bound_bounded<T: Bounded>(x: T, f: bool) -> u8 { let x = std::hint::black_box(x); match T::bounded(&x) { _ if f => 1, _ => 2 } } // HIT unknown_bound_bounded
    pub fn unknown_bound_added<T: Added>(x: T, f: bool) -> u8 { let x = std::hint::black_box(x); match T::added(&x) { _ if f => 1, _ => 2 } } // HIT unknown_bound_added
}
"#;
    let names = [
        "method_direct",
        "path_direct",
        "qualified_direct",
        "bound_direct",
        "method_defaulted",
        "path_defaulted",
        "qualified_defaulted",
        "bound_defaulted",
        "method_blanket",
        "path_blanket",
        "qualified_blanket",
        "bound_blanket",
        "method_bounded",
        "path_bounded",
        "qualified_bounded",
        "bound_bounded",
        "method_added",
        "path_added",
        "qualified_added",
        "bound_added",
        "method_behind",
        "qualified_behind",
        "path_bounded_unsure",
        "unknown_path_direct",
        "unknown_path_defaulted",
        "unknown_path_blanket",
        "unknown_path_bounded",
        "unknown_path_added",
        "unknown_path_behind",
        "unknown_qualified_direct",
        "unknown_qualified_defaulted",
        "unknown_qualified_blanket",
        "unknown_qualified_bounded",
        "unknown_qualified_added",
        "unknown_qualified_behind",
        "unknown_bound_direct",
        "unknown_bound_defaulted",
        "unknown_bound_blanket",
        "unknown_bound_bounded",
        "unknown_bound_added",
    ];
    let hits = names.map(|name| (name, "`Kind::A`, `Kind::B`"));
    check("returned_by_calls", src, &hits);
}

/// The `impl`s that a path may lead to give different types, or the type is that of the value, which
/// is not known.
#[test]
fn a_call_that_may_return_more_than_one_type_shows_no_enum() {
    let src = r#"
pub enum Kind { A, B }
pub enum Other { C, D }

pub struct Left;
pub struct Right;

pub trait Split { type Out; fn split(&self) -> Self::Out; }
impl Split for Left { type Out = Kind; fn split(&self) -> Kind { Kind::A } }
impl Split for Right { type Out = Other; fn split(&self) -> Other { Other::C } }

impl Clone for Kind { fn clone(&self) -> Kind { Kind::A } }

#[no_wildcard_match]
pub fn types_that_differ(f: bool) -> u8 {
    let x = std::hint::black_box(Left);
    match Split::split(&x) { _ if f => 1, _ => 2 }
}

#[no_wildcard_match]
pub fn a_clone_of_an_unknown_value(f: bool) -> u8 {
    let x = std::hint::black_box(Kind::A);
    match Clone::clone(&x) { _ if f => 1, _ => 2 }
}
"#;
    check("more_than_one_type", src, &[]);
}

/// The type of what a trait provides is joined with that of another value, in each way in which two
/// values come together: a wrong one would take the place of the right one. `Turn::turned(x)` of an
/// unknown `x` still gives something that has the methods of the trait.
#[test]
fn what_a_trait_provides_is_joined_with_another_value() {
    let src = r#"
#[derive(Clone, Copy)]
pub enum Kind { A, B }

#[derive(Clone, Copy)]
pub struct Plain;

pub trait State: Sized { fn same(self) -> Self { self } }
impl State for Kind {}

pub trait Any: Sized { fn itself(self) -> Self; fn held(self) -> Self; }
impl<T> Any for T { fn itself(self) -> Self { self } fn held(self) -> T { self } }

pub trait Makes { type Out; fn made(&self) -> Self::Out { loop {} } }
impl Makes for Plain { type Out = Kind; }

pub trait Gives<K> { fn given(&self) -> K { loop {} } }
impl Gives<Kind> for Plain {}

pub trait Turn: Sized { fn turned(self) -> Self { self } fn side(&self) -> Kind { Kind::A } }
impl Turn for Plain {}

#[no_wildcard_match]
mod strict {
    use super::{Any, Gives, Kind, Makes, Plain, State, Turn};

    pub fn by_if(c: bool, k: Kind) -> u8 { let k = if c { k.same() } else { k }; match k { _ if c => 1, _ => 2 } } // HIT by_if
    pub fn by_match(c: bool, k: Kind) -> u8 { let k = match c { true => k.same(), false => k }; match k { _ if c => 1, _ => 2 } } // HIT by_match
    pub fn in_an_array(c: bool, k: Kind) -> u8 { let ks = [k.same(), k]; match ks[0] { _ if c => 1, _ => 2 } } // HIT in_an_array
    pub fn in_a_vec(c: bool, k: Kind) -> u8 { let ks = vec![k.same(), k]; match ks[0] { _ if c => 1, _ => 2 } } // HIT in_a_vec
    pub fn by_unwrap_or(c: bool, k: Kind) -> u8 { let o = if c { Some(k.same()) } else { Some(k) }; match o.unwrap_or(k) { _ if c => 1, _ => 2 } } // HIT by_unwrap_or
    pub fn by_an_assignment(c: bool, k: Kind) -> u8 { let mut k = k.same(); if c { k = Kind::B; } match k { _ if c => 1, _ => 2 } } // HIT by_an_assignment

    pub fn of_any_type(c: bool, k: Kind) -> u8 { let k = if c { k.itself() } else { k }; match k { _ if c => 1, _ => 2 } } // HIT of_any_type
    pub fn of_its_parameter(c: bool, k: Kind) -> u8 { let k = if c { k.held() } else { k }; match k { _ if c => 1, _ => 2 } } // HIT of_its_parameter
    pub fn of_an_associated_type(c: bool, x: Plain) -> u8 { let k = if c { x.made() } else { Kind::A }; match k { _ if c => 1, _ => 2 } } // HIT of_an_associated_type
    pub fn of_a_trait_parameter(c: bool, x: Plain) -> u8 { let k = if c { x.given() } else { Kind::A }; match k { _ if c => 1, _ => 2 } } // HIT of_a_trait_parameter

    pub fn alone(c: bool, k: Kind) -> u8 { match k.same() { _ if c => 1, _ => 2 } } // HIT alone
    pub fn by_a_path(c: bool, k: Kind) -> u8 { match State::same(k) { _ if c => 1, _ => 2 } } // HIT by_a_path
    pub fn of_a_bound<T: Turn>(c: bool, x: T) -> u8 { match x.turned().side() { _ if c => 1, _ => 2 } } // HIT of_a_bound
    pub fn of_an_unknown_value(c: bool, x: Plain) -> u8 { match Turn::turned(std::hint::black_box(x)).side() { _ if c => 1, _ => 2 } } // HIT of_an_unknown_value
}
"#;
    let names = [
        "by_if",
        "by_match",
        "in_an_array",
        "in_a_vec",
        "by_unwrap_or",
        "by_an_assignment",
        "of_any_type",
        "of_its_parameter",
        "of_an_associated_type",
        "of_a_trait_parameter",
        "alone",
        "by_a_path",
        "of_a_bound",
        "of_an_unknown_value",
    ];
    let hits = names.map(|name| (name, "`Kind::A`, `Kind::B`"));
    check("joined_with_another", src, &hits);
}

/// The same joins of values that are no enum, where the program has an enum that a wrong type could
/// lead to: its name is also that of a type parameter and of an associated type.
#[test]
fn what_a_trait_provides_for_a_number_is_no_enum() {
    let src = r#"
pub enum Kind { A, B }
impl State for Kind {}

#[derive(Clone, Copy)]
pub struct Level;

pub trait State: Sized { fn same(self) -> Self { self } }
impl State for u8 {}

pub trait Any: Sized { fn itself(self) -> Self; }
impl<Kind> Any for Kind { fn itself(self) -> Kind { self } }

pub trait Makes { type Kind; fn made(&self) -> Self::Kind { loop {} } }
impl Makes for Level { type Kind = u8; }

pub trait Gives<Kind> { fn given(&self) -> Kind { loop {} } }
impl Gives<u8> for Level {}

pub trait Echoes { fn echo<Kind>(&self, one: Kind) -> Kind { one } }
impl Echoes for Level {}

#[no_wildcard_match]
mod strict {
    use super::{Any, Echoes, Gives, Level, Makes, State};

    pub fn by_if(c: bool, n: u8) -> u8 { let n = if c { n.same() } else { n }; match n { 1 => 1, _ => 2 } }
    pub fn by_match(c: bool, n: u8) -> u8 { let n = match c { true => n.same(), false => n }; match n { 1 => 1, _ => 2 } }
    pub fn in_an_array(n: u8) -> u8 { let ns = [n.same(), n]; match ns[0] { 1 => 1, _ => 2 } }
    pub fn in_a_vec(n: u8) -> u8 { let ns = vec![n.same(), n]; match ns[0] { 1 => 1, _ => 2 } }
    pub fn by_unwrap_or(c: bool, n: u8) -> u8 { let o = if c { Some(n.same()) } else { None }; match o.unwrap_or(n) { 1 => 1, _ => 2 } }
    pub fn by_an_assignment(c: bool, n: u8) -> u8 { let mut n = n.same(); if c { n = 2; } match n { 1 => 1, _ => 2 } }

    pub fn of_any_type(n: u8) -> u8 { match n.itself() { 1 => 1, _ => 2 } }
    pub fn of_an_associated_type(x: Level) -> u8 { match x.made() { 1 => 1, _ => 2 } }
    pub fn of_a_trait_parameter(x: Level) -> u8 { match x.given() { 1 => 1, _ => 2 } }
    pub fn of_a_parameter(x: Level) -> u8 { match x.echo(1u8) { 1 => 1, _ => 2 } }
}
"#;
    check("joined_numbers", src, &[]);
}

/// `Ok(..)` is a variant of the enum of the program here, in the call and in the pattern.
#[test]
fn a_variant_with_a_name_of_result_gives_the_type_of_its_field() {
    let src = r#"
pub enum Kind { A, B }
pub enum Event { Ok(Kind), Err(u8) }
use Event::*;

#[no_wildcard_match]
pub fn by_its_name(f: bool) -> u8 {
    let x = Ok(Kind::A);
    match x { Ok(k) => match k { _ if f => 1, _ => 2 }, Err(n) => match n { 1 => 1, _ => 2 } } // HIT by_its_name
}

#[no_wildcard_match]
pub fn of_a_type_of_the_body(f: bool) -> u8 {
    enum Local { Ok(Kind), Err(u8) }
    use Local::*;
    let x = Ok(Kind::A);
    match x { Ok(k) => match k { _ if f => 1, _ => 2 }, Err(n) => match n { 1 => 1, _ => 2 } } // HIT of_a_type_of_the_body
}

#[no_wildcard_match]
pub fn of_result(x: std::result::Result<u8, Kind>, f: bool) -> u8 {
    match x {
        std::result::Result::Ok(n) => match n { 1 => 1, _ => 2 },
        std::result::Result::Err(k) => match k { _ if f => 1, _ => 2 }, // HIT of_result
    }
}
"#;
    let names = ["by_its_name", "of_a_type_of_the_body", "of_result"];
    let hits = names.map(|name| (name, "`Kind::A`, `Kind::B`"));
    check("variants_named_ok", src, &hits);
}

/// The initializers of a `const` and of a `static` are not checked.
#[test]
fn a_match_in_an_initializer_is_not_reported() {
    let src = r#"
pub enum Kind { A, B }

#[no_wildcard_match]
pub mod strict {
    use super::Kind;

    const FIRST: Kind = Kind::A;
    pub const IN_A_CONST: u8 = match FIRST { Kind::A => 1, _ => 2 };
    pub static IN_A_STATIC: u8 = match FIRST { Kind::B => 1, _ => 2 };

    pub struct Holder;
    impl Holder {
        pub const OF_A_TYPE: u8 = match FIRST { Kind::A => 1, _ => 2 };
    }

    pub fn in_a_function() -> u8 { match FIRST { Kind::A => 1, _ => 2 } } // HIT in_a_function
}
"#;
    let hits = [("in_a_function", "`Kind::B`")];
    check("initializers", src, &hits);
}

/// The program implements a trait of the standard library for one type.
#[test]
fn the_only_impl_of_the_program_tells_the_type_of_a_path_through_a_trait() {
    let src = r#"
pub enum Kind { A, B }

impl std::ops::Add for Kind { type Output = Kind; fn add(self, _: Kind) -> Kind { Kind::A } }

#[no_wildcard_match]
pub fn added(f: bool) -> u8 {
    let x = std::hint::black_box(Kind::A);
    match std::ops::Add::add(x, Kind::B) { _ if f => 1, _ => 2 } // HIT added
}
"#;
    check("the_only_impl", src, &[("added", "`Kind::A`, `Kind::B`")]);
}

/// A bare name that `rsfx` cannot resolve is searched for in the enum of the value, so it takes the
/// type of the value to tell it from a binding. Here the variants are imported through more
/// `use ..::*`s than `rsfx` follows.
#[test]
fn a_variant_behind_many_globs_is_told_by_the_type_of_the_value() {
    let src = r#"
pub enum Kind { A, B }

pub struct Inherits;

pub trait Defaulted { fn defaulted(&self) -> Kind { Kind::A } }
impl Defaulted for Inherits {}

pub mod g0 { pub use super::Kind::*; }
pub mod g1 { pub use super::g0::*; }
pub mod g2 { pub use super::g1::*; }
pub mod g3 { pub use super::g2::*; }
pub mod g4 { pub use super::g3::*; }
pub mod g5 { pub use super::g4::*; }
pub mod g6 { pub use super::g5::*; }
pub mod g7 { pub use super::g6::*; }
pub mod g8 { pub use super::g7::*; }
pub mod g9 { pub use super::g8::*; }
pub mod g10 { pub use super::g9::*; }
pub mod g11 { pub use super::g10::*; }

#[no_wildcard_match]
mod strict {
    use super::g11::*;
    use super::{Defaulted, Inherits};

    pub fn by_a_method(x: Inherits) -> u8 { match x.defaulted() { A => 1, _ => 2 } } // HIT by_a_method

    pub fn by_a_path(x: Inherits) -> u8 {
        let x = std::hint::black_box(x);
        match Defaulted::defaulted(&x) { A => 1, _ => 2 } // HIT by_a_path
    }
}
"#;
    let hits = [("by_a_method", "`Kind::B`"), ("by_a_path", "`Kind::B`")];
    check("many_globs", src, &hits);
}

/// Each call is one of a method that gives a number, and what the type dereferences to has one of
/// the same name that gives a `Kind`. `rustc` takes the method of the trait.
#[test]
fn a_method_of_a_trait_comes_before_that_of_the_deref_target() {
    let src = r#"
pub enum Kind { A, B }

pub struct Inner;
impl Inner {
    pub fn code(&self) -> Kind { Kind::A }
    pub fn by_any(&self) -> Kind { Kind::A }
    pub fn by_clause(&self) -> Kind { Kind::A }
    pub fn by_size(&self) -> Kind { Kind::A }
    pub fn nested(&self) -> Kind { Kind::A }
    pub fn cloned_too(&self) -> Kind { Kind::A }
    pub fn count(&self) -> Kind { Kind::A }
    pub fn len(&self) -> Kind { Kind::A }
    pub fn into(&self) -> Kind { Kind::A }
    pub fn in_const(&self) -> Kind { Kind::A }
    pub fn written_in_fn(&self) -> Kind { Kind::A }
    pub fn at_hand(&self) -> Kind { Kind::A }
    pub fn unnamed(&self) -> Kind { Kind::A }
    pub fn renamed(&self) -> Kind { Kind::A }
}

pub struct Outer(Inner);
impl std::ops::Deref for Outer {
    type Target = Inner;
    fn deref(&self) -> &Inner { &self.0 }
}

pub trait Code { fn code(&self) -> u8; }
impl<T: Send> Code for T { fn code(&self) -> u8 { 1 } }

pub trait ByAny { fn by_any(&self) -> u8; }
impl<T: std::any::Any> ByAny for T { fn by_any(&self) -> u8 { 1 } }

pub trait ByClause { fn by_clause(&self) -> u8; }
impl<T> ByClause for T where T: Sync { fn by_clause(&self) -> u8 { 1 } }

pub trait BySize { fn by_size(&self) -> u8; }
impl<T: ?Sized> BySize for T { fn by_size(&self) -> u8 { 1 } }

pub trait Every {}
impl<T> Every for T {}
pub trait Nested { fn nested(&self) -> u8; }
impl<T: Every> Nested for T { fn nested(&self) -> u8 { 1 } }

// `&Outer` is `Clone`, and `Outer` is not.
pub trait ClonedToo { fn cloned_too(&self) -> u8; }
impl<T: Clone> ClonedToo for T { fn cloned_too(&self) -> u8 { 1 } }

impl Iterator for Outer { type Item = u8; fn next(&mut self) -> Option<u8> { None } }
impl ExactSizeIterator for Outer {}
impl From<Outer> for u8 { fn from(_: Outer) -> u8 { 1 } }

pub trait InConst { fn in_const(&self) -> u8 { 1 } }
const _: () = { impl InConst for Outer {} };

pub trait WrittenInFn { fn written_in_fn(&self) -> u8; }
pub fn elsewhere() { impl WrittenInFn for Outer { fn written_in_fn(&self) -> u8 { 1 } } }

pub mod hidden {
    pub trait Unnamed { fn unnamed(&self) -> u8 { 1 } }
    impl Unnamed for super::Outer {}
    pub trait Renamed { fn renamed(&self) -> u8 { 1 } }
    impl Renamed for super::Outer {}
}
pub mod prelude { pub use super::hidden::Unnamed as _; }

#[no_wildcard_match]
mod strict {
    use super::{ByAny, ByClause, BySize, ClonedToo, Code, InConst, Nested, Outer, WrittenInFn};

    pub fn by_a_bound(x: Outer) -> u8 { match x.code() { 1 => 1, _ => 2 } }
    pub fn by_any(x: Outer) -> u8 { match x.by_any() { 1 => 1, _ => 2 } }
    pub fn by_clause(x: Outer) -> u8 { match x.by_clause() { 1 => 1, _ => 2 } }
    pub fn by_size(x: Outer) -> u8 { match x.by_size() { 1 => 1, _ => 2 } }
    pub fn nested(x: Outer) -> u8 { match x.nested() { 1 => 1, _ => 2 } }
    pub fn of_the_reference(x: &Outer) -> u8 { match x.cloned_too() { 1 => 1, _ => 2 } }
    pub fn of_an_iterator(x: Outer) -> u8 { match x.count() { 1 => 1, _ => 2 } }
    pub fn of_a_sized_iterator(x: Outer) -> u8 { match x.len() { 1 => 1, _ => 2 } }
    pub fn of_every_type(x: Outer) -> u8 { match x.into() { 1u8 => 1, _ => 2 } }
    pub fn by_an_impl_in_a_const(x: Outer) -> u8 { match x.in_const() { 1 => 1, _ => 2 } }
    pub fn by_an_impl_in_a_fn(x: Outer) -> u8 { match x.written_in_fn() { 1 => 1, _ => 2 } }
    pub fn by_an_impl_at_hand(x: Outer) -> u8 {
        trait AtHand { fn at_hand(&self) -> u8 { 1 } }
        impl AtHand for Outer {}
        match x.at_hand() { 1 => 1, _ => 2 }
    }
    pub fn by_a_use_at_hand(x: Outer) -> u8 {
        use super::hidden::Unnamed as _;
        match x.unnamed() { 1 => 1, _ => 2 }
    }

    pub mod without_a_name {
        use super::super::Outer;
        use super::super::hidden::Renamed as _;
        use super::super::hidden::Unnamed as _;
        pub fn first(x: Outer) -> u8 { match x.renamed() { 1 => 1, _ => 2 } }
        pub fn second(x: Outer) -> u8 { match x.unnamed() { 1 => 1, _ => 2 } }
    }

    pub mod under_another_name {
        use super::super::Outer;
        use super::super::hidden::Renamed as Other;
        pub fn renamed(x: Outer) -> u8 { match x.renamed() { 1 => 1, _ => 2 } }
    }

    pub mod by_a_prelude {
        use super::super::Outer;
        use super::super::prelude::*;
        pub fn unnamed(x: Outer) -> u8 { match x.unnamed() { 1 => 1, _ => 2 } }
    }
}
"#;
    check("before_the_deref_target", src, &[]);
}

/// The type certainly has no method of the name, so the one of what it dereferences to is called.
#[test]
fn a_method_of_the_deref_target_is_told_where_the_type_has_none() {
    let src = r#"
pub enum Kind { A, B }

pub struct Inner;
impl Inner {
    pub fn unseen(&self) -> Kind { Kind::A }
    pub fn unmet(&self) -> Kind { Kind::A }
    pub fn borrow(&self) -> Kind { Kind::A }
}

pub struct Outer(Inner);
impl std::ops::Deref for Outer {
    type Target = Inner;
    fn deref(&self) -> &Inner { &self.0 }
}

pub trait Marker {}
pub trait Unmet { fn unmet(&self) -> u8; }
impl<T: Marker> Unmet for T { fn unmet(&self) -> u8 { 1 } }

pub mod hidden {
    pub trait Unseen { fn unseen(&self) -> u8 { 1 } }
    impl Unseen for super::Outer {}
}

#[no_wildcard_match]
mod strict {
    use super::{Inner, Outer, Unmet};

    pub fn of_a_trait_out_of_scope(x: Outer, f: bool) -> u8 { match x.unseen() { _ if f => 1, _ => 2 } } // HIT of_a_trait_out_of_scope
    pub fn of_an_unmet_bound(x: Outer, f: bool) -> u8 { match x.unmet() { _ if f => 1, _ => 2 } } // HIT of_an_unmet_bound
    pub fn of_std_out_of_scope(x: Outer, f: bool) -> u8 { match x.borrow() { _ if f => 1, _ => 2 } } // HIT of_std_out_of_scope
    pub fn of_a_type_of_the_body(f: bool) -> u8 {
        struct Local(Inner);
        impl std::ops::Deref for Local {
            type Target = Inner;
            fn deref(&self) -> &Inner { &self.0 }
        }
        let x = Local(Inner);
        match x.unmet() { _ if f => 1, _ => 2 } // HIT of_a_type_of_the_body
    }
}
"#;
    let names = [
        "of_a_trait_out_of_scope",
        "of_an_unmet_bound",
        "of_std_out_of_scope",
        "of_a_type_of_the_body",
    ];
    let hits = names.map(|name| (name, "`Kind::A`, `Kind::B`"));
    check("of_the_deref_target", src, &hits);
}

/// The program has an iterator of its own. What one of another type gives follows from its `Item`.
#[test]
fn an_iterator_that_is_known_by_its_bound_gives_its_item() {
    let src = r#"
pub enum Kind { A, B }

pub struct Lexer;
impl Iterator for Lexer { type Item = Kind; fn next(&mut self) -> Option<Kind> { Some(Kind::A) } }

pub struct Source<I: Iterator<Item = char>> { chars: I }

#[no_wildcard_match]
mod strict {
    use super::{Kind, Lexer, Source};

    pub fn of_an_impl(mut it: impl Iterator<Item = char>) -> u8 { match it.next().unwrap() { ' ' => 1, _ => 2 } }
    pub fn of_a_dyn(it: &mut dyn Iterator<Item = char>) -> u8 { match it.next().unwrap() { ' ' => 1, _ => 2 } }
    pub fn of_a_box(mut it: Box<dyn Iterator<Item = char>>) -> u8 { match it.next().unwrap() { ' ' => 1, _ => 2 } }
    pub fn of_a_bound<I: Iterator<Item = char>>(mut it: I) -> u8 { match it.next().unwrap() { ' ' => 1, _ => 2 } }
    pub fn of_both_ends(mut it: impl DoubleEndedIterator<Item = char>) -> u8 { match it.next().unwrap() { ' ' => 1, _ => 2 } }
    pub fn of_a_length(mut it: impl ExactSizeIterator<Item = char>) -> u8 { match it.next().unwrap() { ' ' => 1, _ => 2 } }
    impl<I: Iterator<Item = char>> Source<I> {
        pub fn of_a_field(&mut self) -> u8 { match self.chars.next().unwrap() { ' ' => 1, _ => 2 } }
    }

    pub fn of_kinds(mut it: impl Iterator<Item = Kind>, f: bool) -> u8 { match it.next().unwrap() { _ if f => 1, _ => 2 } } // HIT of_kinds
    pub fn of_the_lexer(mut it: Lexer, f: bool) -> u8 { match it.next().unwrap() { _ if f => 1, _ => 2 } } // HIT of_the_lexer
}
"#;
    let hits = ["of_kinds", "of_the_lexer"].map(|name| (name, "`Kind::A`, `Kind::B`"));
    check("iterators_by_bound", src, &hits);
}

/// What a pointer holds has a method, or an `impl`, under a name that the pointer has as well.
#[test]
fn a_method_of_what_a_pointer_holds_is_told() {
    let src = r#"
pub enum Kind { A, B }

pub struct Lexer;
impl Iterator for Lexer { type Item = Kind; fn next(&mut self) -> Option<Kind> { Some(Kind::A) } }

pub struct Place;
impl Place {
    fn next(&self) -> Kind { Kind::A }
    fn min(&self, _: u8) -> Kind { Kind::A }
    fn downcast(&self) -> Kind { Kind::A }
}

pub trait Step { fn next(&self) -> Kind; }

pub struct Parser { tokens: Box<Lexer> }

#[no_wildcard_match]
mod strict {
    use super::{Lexer, Parser, Place, Step};
    use std::rc::Rc;

    pub fn by_a_method(x: Parser, f: bool) -> u8 { let mut x = x; match x.tokens.next().unwrap() { _ if f => 1, _ => 2 } } // HIT by_a_method
    pub fn by_a_path(mut x: Box<Lexer>, f: bool) -> u8 { match Iterator::next(&mut x).unwrap() { _ if f => 1, _ => 2 } } // HIT by_a_path
    pub fn in_a_box(x: Box<Place>, f: bool) -> u8 { match x.next() { _ if f => 1, _ => 2 } } // HIT in_a_box
    pub fn in_an_rc(x: Rc<Place>, f: bool) -> u8 { match x.min(1) { _ if f => 1, _ => 2 } } // HIT in_an_rc
    pub fn of_any_name(x: Box<Place>, f: bool) -> u8 { match x.downcast() { _ if f => 1, _ => 2 } } // HIT of_any_name
    pub fn behind_a_trait(x: Box<dyn Step>, f: bool) -> u8 { match x.next() { _ if f => 1, _ => 2 } } // HIT behind_a_trait
}

impl Step for Place { fn next(&self) -> Kind { Kind::A } }
"#;
    let names = [
        "by_a_method",
        "by_a_path",
        "in_a_box",
        "in_an_rc",
        "of_any_name",
        "behind_a_trait",
    ];
    let hits = names.map(|name| (name, "`Kind::A`, `Kind::B`"));
    check("held_by_pointers", src, &hits);
}

/// `Option::<u8>::flatten` is not the method of the standard library, which is for an `Option` in
/// an `Option`. Whether `held` is a `&mut` is not known, and then `insert` is taken for the one of
/// the standard library. A `clone` of a trait of the program is not that of `Clone`.
#[test]
fn a_name_of_the_standard_library_tells_the_function_that_has_it() {
    let src = r#"
pub enum Kind { A, B }

pub trait Flat { fn flatten(self) -> Kind; }
impl Flat for Option<u8> { fn flatten(self) -> Kind { Kind::A } }

pub trait Inserts { fn insert(&self) -> u8; }
impl Inserts for Option<Kind> { fn insert(&self) -> u8 { 1 } }

pub struct Plain;
pub trait Copier { fn clone(&self) -> Kind; }
impl Copier for Plain { fn clone(&self) -> Kind { Kind::A } }

#[no_wildcard_match]
mod strict {
    use super::{Copier, Flat, Inserts, Kind, Plain};

    pub fn for_other_arguments(x: Option<u8>, f: bool) -> u8 { match Option::<u8>::flatten(x) { _ if f => 1, _ => 2 } } // HIT for_other_arguments
    pub fn for_unknown_arguments(f: bool) -> u8 {
        let x = std::hint::black_box(Some(1u8));
        match Option::<u8>::flatten(x) { _ if f => 1, _ => 2 } // HIT for_unknown_arguments
    }
    pub fn of_the_standard_library(x: Option<Option<u8>>) -> u8 { match Option::flatten(x) { Some(1) => 1, _ => 2 } }
    pub fn through_a_reference(x: &mut Option<Option<Kind>>, f: bool) -> u8 {
        let held = x.as_mut().unwrap();
        match *held.insert(Kind::A) { _ if f => 1, _ => 2 } // HIT through_a_reference
    }
    pub fn of_the_program(f: bool) -> u8 {
        let x = std::hint::black_box(Plain);
        match Copier::clone(&x) { _ if f => 1, _ => 2 } // HIT of_the_program
    }
}
"#;
    let names = [
        "for_other_arguments",
        "for_unknown_arguments",
        "through_a_reference",
        "of_the_program",
    ];
    let hits = names.map(|name| (name, "`Kind::A`, `Kind::B`"));
    check("names_of_std", src, &hits);
}
