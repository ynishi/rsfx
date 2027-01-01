//! `rsfx fmt`: the layout of the syntax of rsfx and of the Rust around it, which configuration
//! applies, and what leaves every file unchanged.

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use proc_macro2::{Delimiter, TokenStream, TokenTree};

/// Creates a directory with these files and no others.
fn project(name: &str, files: &[(&str, &str)]) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("fmt")
        .join(name);
    if dir.exists() {
        std::fs::remove_dir_all(&dir).unwrap();
    }
    for (file, text) in files {
        let path = dir.join(file);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
    dir
}

fn read(dir: &Path, file: &str) -> String {
    std::fs::read_to_string(dir.join(file)).unwrap()
}

/// Whether the command succeeded, its standard output and its standard error.
fn rsfx(dir: &Path, args: &[&str]) -> (bool, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(dir)
        .args(args)
        .output()
        .unwrap();
    (
        out.status.success(),
        String::from_utf8(out.stdout).unwrap(),
        String::from_utf8(out.stderr).unwrap(),
    )
}

fn nothing() -> (bool, String, String) {
    (true, String::new(), String::new())
}

/// The tokens of the generated Rust after `rustfmt`, without the messages of the contracts, which
/// have the text of the expression. What `rustfmt` adds or removes depending on the width is left
/// out: a comma at the end of a list, and the braces around the one expression of a closure.
fn emitted_tokens(dir: &Path) -> Vec<String> {
    let (ok, code, errors) = rsfx(dir, &["emit-rust", "--force", "main.rsfx"]);
    assert!(ok, "{errors}");
    let mut parts = code.split("\"rsfx ");
    let mut without_messages = parts.next().unwrap().to_string();
    for part in parts {
        let mut escaped = false;
        let end = part.find(|ch: char| {
            let ends = ch == '"' && !escaped;
            escaped = ch == '\\' && !escaped;
            ends
        });
        without_messages.push('"');
        without_messages.push_str(&part[end.unwrap()..]);
    }

    let mut rustfmt = Command::new("rustfmt")
        .args(["--edition", "2024"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdin = rustfmt.stdin.take().unwrap();
    stdin.write_all(without_messages.as_bytes()).unwrap();
    drop(stdin);
    let out = rustfmt.wait_with_output().unwrap();
    assert!(out.status.success(), "{without_messages}");
    let stream: TokenStream = String::from_utf8(out.stdout).unwrap().parse().unwrap();
    let mut tokens = Vec::new();
    flatten(stream, &mut tokens);
    tokens
}

fn flatten(stream: TokenStream, tokens: &mut Vec<String>) {
    for tree in stream {
        match &tree {
            TokenTree::Group(group) => {
                let is_semicolon =
                    |tree: TokenTree| matches!(tree, TokenTree::Punct(p) if p.as_char() == ';');
                let is_body_of_closure = tokens.last().is_some_and(|last| last == "|")
                    && group.delimiter() == Delimiter::Brace
                    && !group.stream().into_iter().any(is_semicolon);
                if is_body_of_closure {
                    flatten(group.stream(), tokens);
                    continue;
                }
                tokens.push(format!("{:?}", group.delimiter()));
                flatten(group.stream(), tokens);
                if tokens.last().is_some_and(|last| last == ",") {
                    tokens.pop();
                }
                tokens.push("end".to_string());
            }
            _ => tokens.push(tree.to_string()),
        }
    }
}

/// Formats a program, and checks that formatting it again changes nothing and that the generated
/// Rust is the same.
fn formatted(name: &str, program: &str) -> String {
    let dir = project(name, &[("main.rsfx", program)]);
    let before = emitted_tokens(&dir);
    let (ok, _, errors) = rsfx(&dir, &["fmt", "main.rsfx"]);
    assert!(ok && errors.is_empty(), "{errors}");
    let text = read(&dir, "main.rsfx");
    assert_eq!(
        rsfx(&dir, &["fmt", "--check", "main.rsfx"]),
        nothing(),
        "{text}"
    );
    assert_eq!(emitted_tokens(&dir), before, "{text}");
    text
}

/// The error for a program that cannot be formatted, which is left as it is.
fn refused(name: &str, program: &str) -> String {
    let dir = project(name, &[("main.rsfx", program)]);
    let (ok, changed, error) = rsfx(&dir, &["fmt", "main.rsfx"]);
    assert!(!ok && changed.is_empty(), "{changed}");
    assert_eq!(read(&dir, "main.rsfx"), program);
    error
}

const HALF: &str = "pub fn half(n:u32)->u32 with {}
requires n>0
ensures result<n { n/2 }

fn main() {}
";

#[test]
fn a_function_with_contracts() {
    insta::assert_snapshot!(formatted("half", HALF), @r"
pub fn half(n: u32) -> u32
    with {}
    requires n > 0
    ensures result < n
{
    n / 2
}

fn main() {}
");
}

#[test]
fn a_lone_with_stays_on_the_line_of_the_signature_if_it_fits() {
    let name = "f".repeat(76);
    let fits = format!("fn {name}() with {{ Console }} {{\n    g();\n}}\n");
    assert_eq!(fits.lines().next().unwrap().len(), 100);
    assert_eq!(formatted("lone_fits", &fits), fits);
    assert_eq!(
        formatted("lone_too_wide", &fits.replacen("fn f", "fn ff", 1)),
        format!("fn f{name}()\n    with {{ Console }}\n{{\n    g();\n}}\n")
    );
}

#[test]
fn the_semicolon_after_the_last_clause_counts_for_the_width() {
    let effect = "E".repeat(82);
    let program = |last: &str| {
        format!(
            "#[effect]\ntrait T {{\n    fn f(&self)\n        with {{ Clock }}\n        {last};\n}}\n"
        )
    };
    let fits = program(&format!("with {{ {effect} }}"));
    assert_eq!(fits.lines().nth(4).unwrap().len(), 100);
    assert_eq!(formatted("semicolon_fits", &fits), fits);
    assert_eq!(
        formatted(
            "semicolon_too_wide",
            &program(&format!("with {{ E{effect} }}"))
        ),
        program(&format!("with {{\n            E{effect},\n        }}"))
    );
}

#[test]
fn a_function_without_a_body_or_with_an_empty_one() {
    let program = "#[effect]
trait Store { fn put(&mut self,n:u32) with {Clock}; fn get(&self)->u32;
fn both(&self) with {Clock} with Extra; fn own(&self)->u32 with {Clock} {1}
fn last(&self) with {Clock} // why
; fn sized(&self) with {Clock} where Self: Sized; }
fn nothing() with {   } {}
fn checked(n:u32) requires n>0 {}
";
    insta::assert_snapshot!(formatted("bodies", program), @r"
#[effect]
trait Store {
    fn put(&mut self, n: u32) with { Clock };
    fn get(&self) -> u32;
    fn both(&self)
        with { Clock }
        with Extra;
    fn own(&self) -> u32 with { Clock } {
        1
    }
    fn last(&self)
        with { Clock } // why
    ;
    fn sized(&self)
    where
        Self: Sized
        with { Clock };
}
fn nothing() with {} {}
fn checked(n: u32)
    requires n > 0
{
}
");
}

#[test]
fn a_signature_on_several_lines_and_a_where() {
    let program = "fn wide(first_argument: &str, second_argument: &str, third_argument: &str, fourth_argument: &str) -> u32 with {} { 1 }
fn before<T>(t:T)->T where T:Clone with {} { t }
fn after<T>(t:T) with {} where T:Clone { g(t) }
fn between<T>(t:T) with {} where T:Clone requires g(&t) { g(t) }
";
    insta::assert_snapshot!(formatted("where", program), @r"
fn wide(
    first_argument: &str,
    second_argument: &str,
    third_argument: &str,
    fourth_argument: &str,
) -> u32
    with {}
{
    1
}
fn before<T>(t: T) -> T
where
    T: Clone,
    with {}
{
    t
}
fn after<T>(t: T)
where
    T: Clone,
    with {}
{
    g(t)
}
fn between<T>(t: T)
where
    T: Clone,
    with {}
    requires g(&t)
{
    g(t)
}
");
}

#[test]
fn several_expressions_in_one_clause_are_on_lines_of_their_own() {
    let program = "fn f(n:u32,m:u32)->u32
requires n>0, m>0
ensures result>0,
covers // which
 n>m, // one
  m>n,
  // last
  m>1 { n+m }
";
    insta::assert_snapshot!(formatted("lists", program), @r"
fn f(n: u32, m: u32) -> u32
    requires
        n > 0,
        m > 0,
    ensures result > 0
    covers
        // which
        n > m, // one
        m > n,
        // last
        m > 1,
{
    n + m
}
");
}

#[test]
fn comments_stay_between_the_same_clauses() {
    let program = "// above
fn f(n: u32) -> u32 // of the signature
// before with
with {} // after with


// between
requires n>0 /* positive */
ensures result>0 // last
// at the end
{ n } // after the body
/// Of g.
fn g(a: u32 /* first */, b: u32) with {} {} // behind
fn h() {}
";
    insta::assert_snapshot!(formatted("comments", program), @r"
// above
fn f(n: u32) -> u32
    // of the signature
    // before with
    with {} // after with

    // between
    requires n > 0 /* positive */
    ensures result > 0 // last
    // at the end
{
    n
} // after the body
/// Of g.
fn g(a: u32 /* first */, b: u32) with {} {} // behind
fn h() {}
");
}

/// `rustfmt` leaves such an expression as it is in Rust, too.
#[test]
fn an_expression_with_a_comment_or_a_long_string_stays_as_written() {
    let long = "a".repeat(100);
    let program = format!(
        "fn f(n: u32, s: &str)
requires n>0
    requires n>1   // why
        &&   n>2
    requires s.contains(\"{long}\")&&n>1
ensures n>3 {{ g(n) }}
"
    );
    assert_eq!(
        formatted("unformatted", &program),
        format!(
            "fn f(n: u32, s: &str)
    requires n > 0
    requires n>1   // why
        &&   n>2
    requires s.contains(\"{long}\")&&n>1
    ensures n > 3
{{
    g(n)
}}
"
        )
    );
}

#[test]
fn a_string_on_several_lines_keeps_its_text() {
    let program = "fn f(s: &str) with {} requires s != r#\"a
  b\"# ensures s != \"c
 d\" { g(s) }
";
    insta::assert_snapshot!(formatted("strings", program), @r##"
fn f(s: &str)
    with {}
    requires s
        != r#"a
  b"#
    ensures s
        != "c
 d"
{
    g(s)
}
"##);
}

/// `rustfmt` changes the tokens of these expressions, and not only their layout.
#[test]
fn an_expression_is_formatted_as_in_rust() {
    let program = "fn f(n: u32) -> Option<u32>
ensures result.is_ok_and(|v| check(v, a_long_name_for_an_argument, another_long_name_for_an_argument, third))
ensures all.iter().all(|value_of_the_entry| value_of_the_entry.is_open() && value_of_the_entry.count() > limit_of_all)
ensures result.is_some_and(|v| { v.is_open() })
ensures (match n { 0 => true, _ => false })
ensures ((n > 0)) { g(n) }
";
    insta::assert_snapshot!(formatted("expressions", program), @r"
fn f(n: u32) -> Option<u32>
    ensures result.is_ok_and(|v| {
        check(
            v,
            a_long_name_for_an_argument,
            another_long_name_for_an_argument,
            third,
        )
    })
    ensures all.iter().all(|value_of_the_entry| {
        value_of_the_entry.is_open() && value_of_the_entry.count() > limit_of_all
    })
    ensures result.is_some_and(|v| v.is_open())
    ensures (match n {
        0 => true,
        _ => false,
    })
    ensures (n > 0)
{
    g(n)
}
");
}

#[test]
fn effect_rows() {
    let long = ["First", "Second", "Third", "Fourth"].map(|name| format!("mut {name}OfTheEffects"));
    let program = format!(
        "type A={{Clock,mut  Store,Conn( Closed->Open ),Audit [ 1 ],a :: B}};
pub type Empty = {{ }};
type NoSemicolon = {{Clock}}

type Long = {{ {} }};
type Commented = {{ Clock, // time
     mut  Store }};
fn f() with {{ {}, }} {{ g() }}
fn h() with {{ Clock, // time
     Store }} {{ g() }}
",
        long.join(","),
        long.join(","),
    );
    insta::assert_snapshot!(formatted("rows", &program), @r"
type A = { Clock, mut Store, Conn(Closed -> Open), Audit[1], a::B };
pub type Empty = {};
type NoSemicolon = { Clock }

type Long = {
    mut FirstOfTheEffects,
    mut SecondOfTheEffects,
    mut ThirdOfTheEffects,
    mut FourthOfTheEffects,
};
type Commented = { Clock, // time
     mut  Store };
fn f()
    with {
        mut FirstOfTheEffects,
        mut SecondOfTheEffects,
        mut ThirdOfTheEffects,
        mut FourthOfTheEffects,
    }
{
    g()
}
fn h()
    with { Clock, // time
     Store }
{
    g()
}
");
}

#[test]
fn attributes_of_rsfx() {
    let program = "#[allow_effects(Clock,mut  Store)] #[deps(n,o)] mod m { }
#[seal_fields(Header :: raw,Header::0)]
#[allow_effects( )]
mod n { #[effect] trait Conn {
#[transition( Closed->Open )] fn open(&self);
fn is_open(&self)->bool; } }
#[seal_fields(
  Header::raw, // the text
  Header::name)]
mod o {}
";
    insta::assert_snapshot!(formatted("attributes", program), @r"
#[allow_effects(Clock, mut Store)]
#[deps(n, o)]
mod m {}
#[seal_fields(Header::raw, Header::0)]
#[allow_effects()]
mod n {
    #[effect]
    trait Conn {
        #[transition(Closed -> Open)]
        fn open(&self);
        fn is_open(&self) -> bool;
    }
}
#[seal_fields(
  Header::raw, // the text
  Header::name)]
mod o {}
");
}

#[test]
fn bodies() {
    let program = "#[effect] trait Clock { fn now(&self)->u64; }
struct Fixed(u64); impl Clock for Fixed { fn now(&self)->u64 { self.0 } }
fn each(step: impl Fn()->u64)->u64 with {Clock} { step() }
struct S;
impl S { fn a(&self)->u64 with {Clock} { Clock::now() }
fn run(&self)->u64 {
//! Inner.
#![allow(unused)]
using Clock=Fixed(1); fn inner()->u64 { using mut Clock = Fixed(2) ; Clock::now() }
let covers = 1; let zz_top = move || covers;
each(with || { self.a() }); assert!(each(with || self.a())>0); inner() } }
";
    insta::assert_snapshot!(formatted("in_bodies", program), @r"
#[effect]
trait Clock {
    fn now(&self) -> u64;
}
struct Fixed(u64);
impl Clock for Fixed {
    fn now(&self) -> u64 {
        self.0
    }
}
fn each(step: impl Fn() -> u64) -> u64 with { Clock } {
    step()
}
struct S;
impl S {
    fn a(&self) -> u64 with { Clock } {
        Clock::now()
    }
    fn run(&self) -> u64 {
        //! Inner.
        #![allow(unused)]
        using Clock = Fixed(1);
        fn inner() -> u64 {
            using mut Clock = Fixed(2);
            Clock::now()
        }
        let covers = 1;
        let zz_top = move || covers;
        each(with || self.a());
        assert!(each(with || self.a()) > 0);
        inner()
    }
}
");
}

#[test]
fn code_that_is_not_to_be_formatted_stays_as_it_is() {
    let program = "#[rustfmt::skip]
fn f( n:u32 )->u32 with   {}
  requires  n>0 { using  Clock=a( 1 ); n }

mod m { #![rustfmt::skip]
fn f<T>( t:T )  with {} where T:Clone { g( 1 ) }
#[allow_effects( )] mod k { type A  =  {Clock}; }
#[effect] trait T { fn a( &self )  with   {Clock}; } }

#[effect]
trait U {
    #[rustfmt::skip]
    fn a( &self )  with   {Clock};
    fn b(&self) with { Clock };
}
";
    assert_eq!(formatted("skip", program), program);

    let files = [
        ("main.rsfx", HALF),
        ("rustfmt.toml", "disable_all_formatting = true\n"),
    ];
    let dir = project("disabled", &files);
    assert_eq!(rsfx(&dir, &["fmt", "main.rsfx"]), nothing());
    assert_eq!(rsfx(&dir, &["fmt", "--check", "main.rsfx"]), nothing());
    assert_eq!(read(&dir, "main.rsfx"), HALF);
}

/// The names that stand in for the syntax of rsfx are not in the source, and there are enough.
#[test]
fn a_source_with_many_clauses_or_with_every_short_name() {
    let functions = (0..300).map(|nth| format!("fn f{nth}(n: u32) requires n>{nth} {{ g(n) }}\n"));
    let text = formatted("many", &functions.collect::<String>());
    let expected = (0..300)
        .map(|nth| format!("fn f{nth}(n: u32)\n    requires n > {nth}\n{{\n    g(n)\n}}\n"))
        .collect::<String>();
    assert_eq!(text, expected);

    let pairs = ('a'..='z').flat_map(|a| ('a'..='z').map(move |b| format!(" {a}{b}")));
    let comment = format!("//{}\n", pairs.collect::<String>());
    assert_eq!(
        formatted("every_name", &format!("{comment}{HALF}")),
        format!("{comment}{}", formatted("half_again", HALF))
    );
}

#[test]
fn a_comment_that_rustfmt_drops_is_an_error() {
    let program = "fn f() {}\nfn a() /* one */ -> u32 with {} { 1 }\n";
    let error = refused("dropped", program);
    assert!(error.contains("main.rsfx: line 2: "), "{error}");
    assert!(error.contains("(`one`)"), "{error}");

    let error = refused("dropped_marks", &program.replace("one", "***"));
    assert!(error.contains("main.rsfx: line 2: "), "{error}");
    assert!(error.contains("(`/* *** */`)"), "{error}");
}

#[test]
fn a_syntax_error_names_its_line() {
    let function = "fn f(n: u32)\n    requires n > 0\n{\n    g(n)\n}\n";
    for (name, program, line) in [
        ("in_struct", format!("{function}struct S {{ a: }}\n"), 6),
        ("in_clause", function.replace("n > 0", "n >"), 2),
        // `rsfx` finds these, and not `rustfmt`.
        ("in_body", function.replace("g(n)", "g(n"), 5),
        ("semicolon", function.replace("n > 0", "n > 0;"), 2),
    ] {
        let error = refused(name, &program);
        assert!(
            error.contains(&format!("main.rsfx: line {line}: ")),
            "{error}"
        );
    }
}

#[test]
fn an_error_in_one_file_leaves_every_file_unchanged() {
    let broken = "struct S { a: }\n";
    let files = [("main.rsfx", HALF), ("other.rsfx", broken)];
    let dir = project("two_files", &files);
    let (ok, changed, error) = rsfx(&dir, &["fmt", "main.rsfx", "other.rsfx"]);
    assert!(!ok && changed.is_empty(), "{changed}");
    assert!(error.contains("other.rsfx: line 1: "), "{error}");
    for (file, text) in files {
        assert_eq!(read(&dir, file), text);
    }
}

/// `rustfmt` sorts the `mod` declarations, and each keeps its attributes.
#[test]
fn the_files_of_the_modules_are_formatted_too() {
    let main = "#[allow_effects(Clock)]\nmod low;\n#[allow_effects( )]\nmod high;\nmod gone;\n\nmod  same { }\n";
    let files = [
        ("main.rsfx", main),
        ("low.rsfx", "pub mod deep;\n"),
        ("low/deep.rsfx", "pub fn f()   {}\n"),
        ("high.rsfx", "pub fn g()   {}\n"),
    ];
    let dir = project("modules", &files);
    let (ok, changed, missing) = rsfx(&dir, &["fmt", "main.rsfx", "main.rsfx"]);
    assert!(ok, "{missing}");
    assert_eq!(changed, "main.rsfx\nlow/deep.rsfx\nhigh.rsfx\n");
    assert!(
        missing.starts_with("main.rsfx:5: `mod gone` is not formatted: there is no file"),
        "{missing}"
    );
    assert_eq!(
        read(&dir, "main.rsfx"),
        "mod gone;\n#[allow_effects()]\nmod high;\n#[allow_effects(Clock)]\nmod low;\n\nmod same {}\n"
    );
    assert_eq!(read(&dir, "low/deep.rsfx"), "pub fn f() {}\n");
    assert_eq!(read(&dir, "low.rsfx"), "pub mod deep;\n");
}

#[test]
fn the_configuration_of_the_directory_applies_to_rust_and_to_the_clauses() {
    let program = "fn f(n: u32) -> u32 with { Console, Clock, mut Store, Conn } requires n > 0 && n < 1000 && n != 500 { n }\nfn g() with { Console } { f(1); }\n";
    let files = [
        ("sub/main.rsfx", program),
        ("rustfmt.toml", "max_width = 40\nhard_tabs = true\n"),
    ];
    let dir = project("configuration", &files);
    assert!(rsfx(&dir, &["fmt", "sub/main.rsfx"]).0);
    assert_eq!(
        read(&dir, "sub/main.rsfx"),
        "fn f(n: u32) -> u32
\twith {
\t\tConsole,
\t\tClock,
\t\tmut Store,
\t\tConn,
\t}
\trequires n > 0
\t\t&& n < 1000
\t\t&& n != 500
{
\tn
}
fn g() with { Console } {
\tf(1);
}
"
    );
    let inside = dir.join("sub");
    assert_eq!(
        rsfx(&inside, &["fmt", "--check", "main.rsfx"]),
        nothing(),
        "the same configuration applies to a path without a directory"
    );
}

#[test]
fn the_newlines_of_a_file_are_kept() {
    let crlf = |text: &str| text.replace('\n', "\r\n");
    let dir = project("newlines", &[("main.rsfx", &crlf(HALF))]);
    assert!(rsfx(&dir, &["fmt", "main.rsfx"]).0);
    let expected = crlf(&formatted("newlines_unix", HALF));
    assert_eq!(read(&dir, "main.rsfx"), expected);
}

#[test]
fn check_names_each_file_that_is_not_formatted_and_changes_none() {
    let files = [
        ("main.rsfx", HALF),
        ("good.rsfx", "fn main() with { Console } {}\n"),
    ];
    let dir = project("check", &files);
    assert_eq!(
        rsfx(&dir, &["fmt", "main.rsfx", "good.rsfx", "--check"]),
        (false, "main.rsfx\n".to_string(), String::new())
    );
    assert_eq!(read(&dir, "main.rsfx"), HALF);
    assert_eq!(rsfx(&dir, &["fmt", "--check", "good.rsfx"]), nothing());
}

#[test]
fn formatting_an_example_changes_neither_it_nor_its_program() {
    let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples");
    let mut count = 0;
    for entry in std::fs::read_dir(examples).unwrap() {
        let path = entry.unwrap().path();
        let stem = path.file_stem().unwrap().to_str().unwrap().to_string();
        if path.is_file() {
            let source = std::fs::read_to_string(&path).unwrap();
            let name = format!("example_{stem}");
            assert_eq!(formatted(&name, &source), source, "{stem}");
        } else {
            assert_eq!(rsfx(&path, &["fmt", "--check", "main.rsfx"]), nothing());
        }
        count += 1;
    }
    assert!(count > 0);
}

/// `rustfmt` writes a second `,` before a comment that follows the arm of a `match`. Such code is
/// found wherever it is, also where rsfx does not read it.
#[test]
fn invalid_rust_from_rustfmt_is_never_written() {
    let value = "match t() { Some(T { id /* one */ }) => id, /* two */ None => 0 }";
    for (name, program) in [
        (
            "invalid_body",
            format!("fn main() {{}}\nfn f() -> u32 {{ {value} }}\n"),
        ),
        (
            "invalid_const",
            format!("fn main() {{}}\nconst A: u32 = {value};\n"),
        ),
        (
            "invalid_argument",
            format!("fn main() {{}}\nfn f() {{ assert_eq!({value}, 1); }}\n"),
        ),
    ] {
        let error = refused(name, &program);
        assert!(
            error.contains("main.rsfx: line 2: `rustfmt` returned code that is not valid Rust"),
            "{name}: {error}"
        );
    }
}
