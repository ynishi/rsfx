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

    // Two structs are named `Holder`, so only the name of the type of a field is known.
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
        ("of_a_name_alone", "variants of `E`"),
        ("of_a_name_with_a_const", "variants of `E`"),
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
