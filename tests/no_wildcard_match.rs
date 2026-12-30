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
