//! Integration tests for `#[seal_fields(..)]`: which code uses a sealed field (`E0412`), which uses
//! cannot be inferred (`W0405`), which names the attribute accepts (`E0413`), and what remains in
//! the generated Rust.

use std::path::{Path, PathBuf};
use std::process::Command;

fn write_files(name: &str, files: &[(&str, &str)]) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("seal_fields")
        .join(name);
    std::fs::create_dir_all(&dir).unwrap();
    for (rel, text) in files {
        std::fs::write(dir.join(rel), text).unwrap();
    }
    dir
}

fn rsfx(dir: &Path, args: &[&str]) -> (bool, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(dir)
        .args(["--work-dir", "work"])
        .args(args)
        .output()
        .unwrap();
    let text = [out.stdout, out.stderr].concat();
    (out.status.success(), String::from_utf8(text).unwrap())
}

/// The line numbers of the diagnostics with this code in `output`, sorted.
fn lines_of(output: &str, code: &str) -> Vec<usize> {
    let mut lines: Vec<usize> = output
        .lines()
        .filter(|line| line.contains(&format!("[{code}]")))
        .map(|line| line.split(':').nth(1).unwrap().parse().unwrap())
        .collect();
    lines.sort_unstable();
    lines
}

/// The line numbers of the lines of `src` that end with `// <mark>`.
fn marked(src: &str, mark: &str) -> Vec<usize> {
    let mark = format!("// {mark}");
    let lines = src.lines().enumerate();
    lines
        .filter(|(_, line)| line.trim_end().ends_with(&mark))
        .map(|(at, _)| at + 1)
        .collect()
}

/// Checks `src` and asserts that the diagnostics match its markers: a `// SEALED` line has `E0412`,
/// a `// UNSURE` line has `W0405`.
fn check(name: &str, src: &str) -> String {
    let dir = write_files(name, &[("main.rsfx", src)]);
    let (ok, output) = rsfx(&dir, &["check", "main.rsfx"]);
    assert_eq!(
        lines_of(&output, "E0412"),
        marked(src, "SEALED"),
        "E0412\n{output}"
    );
    assert_eq!(
        lines_of(&output, "W0405"),
        marked(src, "UNSURE"),
        "W0405\n{output}"
    );
    assert_eq!(ok, marked(src, "SEALED").is_empty(), "{output}");
    output
}

const AST: &str = r#"
mod ast {
    #[derive(Debug, Clone, Default)]
    pub struct Attr { pub text: String, pub line: usize }
    pub struct Note { pub text: String }
    pub struct Pair(pub u8, pub u8, pub u8);
    pub enum Part { Attr { text: String }, Other(u8) }
}

#[seal_fields(Attr::text, Pair::0)]
#[seal_fields(super::ast::Pair::2)]
mod classifier {
    use super::ast::Attr;
    use super::ast::*;

    pub fn is_special(attr: &Attr) -> bool { attr.text == "special" }
    pub fn first(pair: &Pair) -> u8 { pair.0 + pair.2 }
    pub mod inner {
        pub fn len(attr: &crate::ast::Attr) -> usize { attr.text.len() }
    }
    #[macro_export]
    macro_rules! text_of { ($a:expr) => { $a.text.len() } }
}
"#;

fn with_ast(consumer: &str) -> String {
    format!(
        "{AST}\nmod consumer {{\n    use super::ast::{{self, Attr, Note, Pair, Part}};\n{consumer}\n}}\nfn main() {{}}\n"
    )
}

#[test]
fn example_from_the_issue() {
    let src = r##"
mod ast {
    pub struct Attr {
        pub text: String,
    }
}

#[seal_fields(Attr::text)]
mod classifier {
    use super::ast::Attr;

    pub fn is_special(attr: &Attr) -> bool {
        attr.text == "#[special]"
    }
}

mod consumer {
    use super::ast::Attr;

    pub fn check(attr: &Attr) -> bool {
        attr.text.starts_with("#[special") // SEALED
    }
}

fn main() {}
"##;
    let output = check("issue", src);
    assert!(
        output.contains("function `check` in module `consumer` uses the field `Attr::text`, which `#[seal_fields(..)]` restricts to module `classifier`"),
        "{output}"
    );
}

#[test]
fn every_use_of_a_sealed_field_is_reported() {
    check(
        "uses",
        &with_ast(
            r#"
    pub fn read(a: &Attr) -> usize {
        let n = a.text.len(); // SEALED
        let r = &a.text; // SEALED
        n + r.len()
    }
    pub fn change(a: &mut Attr) {
        a.text = String::new(); // SEALED
        a.text.push('x'); // SEALED
        std::mem::take(&mut a.text); // SEALED
    }
    pub fn raw(a: &Attr) -> bool {
        let p = &raw const a.text; // SEALED
        p.is_null()
    }
    pub fn show(a: &Attr) {
        assert!(!a.text.is_empty()); // SEALED
        let _ = format!("{}", a.text); // SEALED
        let _ = format!("{t}", t = a.text); // SEALED
        let _ = vec![a.text.clone(); 2]; // SEALED
    }
    pub fn through(all: &[Attr], made: fn() -> Attr) -> usize {
        for a in all {
            let _ = a.text.len(); // SEALED
        }
        let _ = made();
        all.iter().map(|a| a.text.len()).sum() // SEALED
    }
    pub fn boxed(a: Box<Attr>, b: Option<ast::Attr>) -> usize {
        let n = a.text.len(); // SEALED
        match b {
            Some(b) => n + b.text.len(), // SEALED
            None => n,
        }
    }
    pub fn error(r: Result<u8, u8>, a: Attr) -> u8 {
        r.expect_err(a.text.as_str()) // SEALED
    }
    fn make() -> Attr { Attr { text: String::new(), line: 0 } }
    pub fn of_a_call() -> usize { make().text.len() } // SEALED
"#,
        ),
    );
}

#[test]
fn pattern_binding_a_sealed_field_is_a_use() {
    check(
        "patterns",
        &with_ast(
            r#"
    pub fn short(a: Attr) -> String {
        let Attr { text, .. } = a; // SEALED
        text
    }
    pub fn long(a: &Attr) -> bool {
        match a {
            Attr { text: t, line: 0 } => t.is_empty(), // SEALED
            Attr { line, .. } => *line > 1,
        }
    }
    pub fn head(Attr { text, .. }: &Attr) -> usize { text.len() } // SEALED
    pub fn asked(a: &Attr) -> bool {
        matches!(a, Attr { text, .. } if text.is_empty()) // SEALED
    }
    pub fn guarded(a: Option<&Attr>) -> bool {
        matches!(a, Some(a) if a.text.is_empty()) // SEALED
    }
    pub fn assigned(a: Attr) -> String {
        let text;
        Attr { text, .. } = a; // SEALED
        text
    }
    pub fn tuple(p: Pair, q: Pair, r: Pair) -> u8 {
        let Pair(a, ..) = p; // SEALED
        let Pair(.., b) = q; // SEALED
        let Pair(_, c, _) = r;
        a + b + c
    }
    pub fn free(a: Attr) -> usize {
        let Attr { text: _, line } = a;
        line
    }
"#,
        ),
    );
}

#[test]
fn accepts_code_that_does_not_use_the_field() {
    check(
        "free",
        &with_ast(
            r#"
    pub fn make(line: usize) -> Attr {
        let base = Attr { text: "x".to_string(), line };
        Attr { line: 1, ..base }
    }
    pub fn other(a: &Attr, n: &Note, p: &Pair) -> usize {
        a.line + n.text.len() + p.1 as usize
    }
    pub fn of_note(Note { text }: Note) -> String { text }
    pub fn variant(p: Part) -> usize {
        match p {
            Part::Attr { text } => text.len(),
            Part::Other(n) => n as usize,
        }
    }
    pub fn tuple(t: (u8, u8)) -> u8 { t.0 }
    pub fn asks(a: &Attr) -> usize {
        usize::from(crate::classifier::is_special(a)) + crate::classifier::inner::len(a)
    }
    pub fn through_its_macro(a: &Attr) -> usize { crate::text_of!(a) }
"#,
        ),
    );
}

#[test]
fn checks_code_in_every_location() {
    check(
        "places",
        &with_ast(
            r#"
    impl std::fmt::Display for Attr {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str(&self.text) // SEALED
        }
    }
    use super::ast::Attr as Raw;
    impl Raw {
        pub fn own(&self) -> usize { self.text.len() } // SEALED
    }
    const ZERO: Pair = Pair(1, 2, 3);
    pub const FIRST: u8 = ZERO.0; // UNSURE
    pub fn nested(a: &Attr) -> usize {
        fn inner(a: &Attr) -> usize { a.text.len() } // SEALED
        struct S;
        impl S {
            fn f(a: &Attr) -> usize { a.text.len() } // SEALED
        }
        inner(a) + S::f(a)
    }
    pub fn promise(a: Attr) -> Attr
        requires a.text.len() < 9 // SEALED
        ensures result.text.len() < 9 // SEALED
    {
        a
    }
    impl ast::Note {
        pub fn same(&self, a: &Attr) -> bool
            requires self.text.len() < 9 && a.text.len() < 9 // SEALED
        {
            self.text.is_empty() && a.line == 0
        }
    }
"#,
        ),
    );
}

#[test]
fn uninferred_receiver_type_is_a_warning() {
    let output = check(
        "unsure",
        &with_ast(
            r#"
    pub struct Lent<'a>(pub &'a Attr);
    impl std::ops::Deref for Lent<'_> {
        type Target = Attr;
        fn deref(&self) -> &Attr { self.0 }
    }
    pub fn deref(l: Lent<'_>) -> usize { l.text.len() } // UNSURE
    pub fn bound<T: std::ops::Deref<Target = Attr>>(t: T) -> usize { t.text.len() } // UNSURE
    macro_rules! len { ($a:expr) => { $a.text.len() } }
    pub fn own_macro(a: &Attr) -> usize { len!(a) } // SEALED
    macro_rules! odd { ($($t:tt)*) => { 0 } }
    pub fn unread(a: &Attr) -> usize {
        let _ = a;
        let n: usize = odd!(a => a.text);
        n + odd!(a => Attr { text, .. })
    }
    pub fn guard(m: &std::sync::Mutex<Attr>) -> usize {
        let held: std::sync::MutexGuard<'_, Attr> = m.lock().unwrap();
        held.text.len() // UNSURE
    }
    pub fn written(l: Lent<'_>) -> usize {
        let a: &Attr = &l;
        a.text.len() // SEALED
    }
"#,
        ),
    );
    assert!(
        output.contains("function `deref` in module `consumer` may use the field `Attr::text`, which `#[seal_fields(..)]` restricts to module `classifier`: rsfx cannot infer the type of the value; add a type annotation"),
        "{output}"
    );
}

#[test]
fn same_named_structs_are_distinguished() {
    check(
        "one_name",
        r#"
mod a { pub struct Output { pub status: u8 } }
mod b {
    pub struct Output { pub status: u8 }
    pub struct Holds { pub out: Output }
}
#[seal_fields(crate::a::Output::status)]
mod reader {}
mod user {
    pub fn sealed(o: &crate::a::Output) -> u8 { o.status } // SEALED
    pub fn other(o: &crate::b::Output) -> u8 { o.status }
    pub fn held(h: &crate::b::Holds) -> u8 { h.out.status }
    pub fn outside(o: &std::process::Output) -> bool { o.status.success() }
    pub fn imported(o: u8) -> bool {
        use std::process::Output;
        fn f(o: &Output) -> bool { o.status.success() }
        let _: fn(&Output) -> bool = f;
        o == 0
    }
}
fn main() {}
"#,
    );
}

#[test]
fn external_type_is_not_confused_with_a_local_type_of_the_same_name() {
    check(
        "outside",
        r#"
mod own {
    pub struct Report { pub status: u8 }
    pub struct Command { pub last: Report }
    impl Command {
        pub fn output(&self) -> Result<Report, ()> { Ok(Report { status: 0 }) }
    }
}
#[seal_fields(crate::own::Report::status)]
mod reader {}
mod user {
    pub fn outside(c: &mut std::process::Command) -> bool {
        c.output().unwrap().status.success() // UNSURE
    }
    pub fn told(c: &mut std::process::Command) -> bool {
        let out: std::process::Output = c.output().unwrap();
        out.status.success()
    }
    pub fn own(c: &crate::own::Command) -> u8 {
        let n = c.output().unwrap().status; // SEALED
        n + c.last.status // SEALED
    }
}
fn main() {}
"#,
    );
}

#[test]
fn same_named_types_do_not_share_field_types() {
    check(
        "lent",
        r#"
mod a {
    pub struct Out { pub status: u8 }
    pub struct Holds { pub out: Out }
    pub struct Wrap(pub Out);
}
mod b {
    pub struct Out { pub status: u8 }
    pub struct Holds { pub out: Out }
    pub struct Wrap(pub Out);
    impl Holds { pub fn get(&self) -> &Out { &self.out } }
}
#[seal_fields(crate::a::Out::status)]
mod reader {}
mod user {
    pub fn field(h: &crate::b::Holds) -> u8 { h.out.status }
    pub fn method(h: &crate::b::Holds) -> u8 { h.get().status }
    pub fn pattern(h: &crate::b::Holds) -> u8 {
        let crate::b::Holds { out } = h;
        out.status
    }
    pub fn tuple(w: crate::b::Wrap) -> u8 {
        let crate::b::Wrap(out) = w;
        out.status
    }
    pub fn told(h: &crate::b::Holds) -> u8 {
        let out: &crate::b::Out = &h.out;
        out.status
    }
}
fn main() {}
"#,
    );
}

#[test]
fn infers_types_returned_by_trait_methods() {
    check(
        "traits",
        &with_ast(
            r#"
    pub trait Has {
        fn attr(&self) -> &Attr;
        fn made(&self) -> Attr { Attr { text: String::new(), line: 0 } }
        fn len(&self) -> usize { self.made().text.len() } // SEALED
    }
    pub fn dynamic(h: &dyn Has) -> usize { h.made().text.len() } // SEALED
    pub fn bound<H: Has>(h: H) -> usize { h.made().text.len() } // SEALED
    pub fn implied(h: impl Has) -> usize { h.made().text.len() } // SEALED
    pub fn declared(h: &dyn Has) -> usize { h.attr().text.len() } // UNSURE
    #[effect]
    trait Store { fn load(&self) -> Attr; }
    pub fn of_an_effect() -> usize with { Store } { Store::load().text.len() } // SEALED
"#,
        ),
    );
}

#[test]
fn local_tuple_struct_shadowing_a_sealed_one_is_accepted() {
    check(
        "shadow",
        r#"
mod ast { pub struct Pair(pub u8); }
#[seal_fields(crate::ast::Pair::0)]
mod reader {}
mod user {
    use crate::ast::Pair;
    pub fn sealed(p: Pair) -> u8 {
        let Pair(a, ..) = p; // SEALED
        a
    }
    pub fn shadowed() -> u8 {
        struct Pair(u8, u8, u8);
        let Pair(.., a, b) = Pair(1, 2, 3);
        let Pair(c, _, _) = Pair(1, 2, 3);
        a + b + c
    }
}
fn main() {}
"#,
    );
}

#[test]
fn checks_macro_arguments() {
    check(
        "macros",
        &with_ast(
            r#"
    macro_rules! quote { ($($t:tt)*) => { stringify!($($t)*) } }
    macro_rules! made { ($e:expr) => { $e } }
    pub fn quoted() -> usize { quote!(#a.text).len() }
    pub fn given(text: String, a: &Attr) -> usize {
        let one = made!(Attr { text, line: 1 });
        let two = made!(a.text.len()); // SEALED
        one.line + two
    }
"#,
        ),
    );
}

/// The messages of the diagnostics on the lines of `src` with this mark, without the line.
fn messages<'o>(output: &'o str, src: &str, mark: &str) -> Vec<&'o str> {
    let lines = marked(src, mark);
    let message = |line: &'o str| {
        let (at, message) = line.split_once("main.rsfx:")?.1.split_once(": ")?;
        lines.contains(&at.parse().ok()?).then_some(message)
    };
    output.lines().filter_map(message).collect()
}

/// The type of the value that a macro makes, and what it does with its arguments, are known.
#[test]
fn the_code_of_a_macro_is_checked_where_it_is_called() {
    check_all(&[
        (
            "macro-value",
            format!(
                "{TWO_ORDERS}
fn make() -> order::Order {{ order::Order::new() }}
fn make_other() -> other::Order {{ other::Order::new() }}
macro_rules! made {{ () => {{ make() }}; }}
macro_rules! other {{ () => {{ make_other() }}; }}
fn sealed() -> u32 {{
    let order = made!();
    order.total // SEALED
}}
fn free() -> u32 {{
    let order = other!();
    order.total
}}"
            ),
        ),
        (
            "macro-drops-and-declares",
            format!(
                "{TWO_ORDERS}
macro_rules! ignore {{ ($($t:tt)*) => {{ 1u32 }}; }}
macro_rules! declare {{ () => {{ struct Order {{ total: u32 }} }}; }}
fn dropped() -> u32 {{ ignore!(order::Order {{ total: 1 }}) }}
fn count() -> u32 {{
    declare!();
    let order = Order {{ total: 1 }};
    order.total
}}"
            ),
        ),
        (
            "macro-pattern",
            format!(
                "{TWO_ORDERS}
macro_rules! total {{ ($e:expr) => {{ {{ let order::Order {{ total }} = $e; total }} }}; }}
macro_rules! bound {{ ($p:pat) => {{ $p }}; }}
fn by_the_macro() -> u32 {{ total!(order::Order::new()) }} // SEALED
fn as_argument() -> u32 {{
    let bound!(order::Order {{ total }}) = order::Order::new(); // SEALED
    1
}}"
            ),
        ),
        // The line is that of the argument, once for both uses.
        (
            "macro-argument",
            format!(
                "{TWO_ORDERS}
macro_rules! twice {{ ($e:expr) => {{ $e + $e }}; }}
macro_rules! field {{ ($e:expr, $f:ident) => {{ $e.$f }}; }}
fn used(order: &order::Order) -> u32 {{
    twice!(
        order.total // SEALED
    ) + field!(
        order,
        total // SEALED
    )
}}"
            ),
        ),
        (
            "macro-of-the-body",
            format!(
                "{TWO_ORDERS}
fn f(order: &order::Order, other: &other::Order) -> u32 {{
    macro_rules! total {{ ($e:expr) => {{ $e.total }}; }}
    total!(other)
        + total!(order) // SEALED
        + total!(order) // SEALED
}}"
            ),
        ),
        (
            "macro-of-the-body-that-is-accepted",
            format!(
                "{TWO_ORDERS}
fn f(other: &other::Order) -> u32 {{
    macro_rules! total {{ ($e:expr) => {{ $e.total }}; }}
    total!(other)
}}"
            ),
        ),
        // Where the type of the second one is unknown, the error for the first one says enough.
        (
            "macro-of-the-body-with-an-unknown-type",
            format!(
                "{TWO_ORDERS}
fn f(order: &order::Order, held: std::sync::MutexGuard<'_, order::Order>) -> u32 {{
    macro_rules! total {{ ($e:expr) => {{ $e.total }}; }}
    total!(order) // SEALED
        + total!(held)
}}"
            ),
        ),
        (
            "macro-in-a-contract",
            format!(
                "{TWO_ORDERS}
macro_rules! total {{ ($e:expr) => {{ $e.total }}; }}
fn f(order: &order::Order) -> u32
    requires total!(order) > 0 // SEALED
{{
    1
}}"
            ),
        ),
    ]);
}

/// The code of a macro counts as code of the module that defines it, also where it is called.
#[test]
fn a_macro_may_access_what_its_module_may() {
    check_all(&[(
        "macro-of-another-module",
        "mod ast { pub struct Attr { pub text: u32 } }
#[seal_fields(crate::ast::Attr::text)]
mod classifier {
    macro_rules! text { ($a:expr) => { $a.text }; }
    pub(crate) use text;
    pub fn own(a: &crate::ast::Attr) -> u32 { crate::classifier::text!(a) }
    pub fn of_another(a: &crate::ast::Attr) -> u32 { crate::consumer::raw!(a) } // SEALED
}
mod consumer {
    macro_rules! raw { ($a:expr) => { $a.text }; }
    pub(crate) use raw;
    pub fn allowed(a: &crate::ast::Attr) -> u32 { crate::classifier::text!(a) }
    pub fn passed(a: &crate::ast::Attr) -> u32 {
        crate::classifier::text!(crate::ast::Attr { text: a.text }) // SEALED
    }
}"
        .to_string(),
    )]);
}

#[test]
fn the_message_names_the_macro_and_its_module() {
    let src = "mod ast { pub struct Attr { pub text: u32 } }
#[seal_fields(crate::ast::Attr::text)]
mod classifier {}
mod consumer {
    macro_rules! len { ($a:expr) => { $a.text }; }
    pub(crate) use len;
    pub fn own_macro(a: &crate::ast::Attr) -> u32 { len!(a) } // SEALED
}
macro_rules! outer { ($a:expr) => { crate::consumer::len!($a) }; }
macro_rules! id { ($e:expr) => { $e }; }
fn nested(a: &ast::Attr) -> u32 { outer!(a) } // SEALED
fn of_body(a: &ast::Attr) -> u32 {
    macro_rules! text { () => { a.text }; }
    text!() // SEALED
}
fn argument(a: &ast::Attr) -> u32 { id!(a.text) } // SEALED
fn main() {}
";
    let output = check("macro-named", src);
    let rest =
        "the field `Attr::text`, which `#[seal_fields(..)]` restricts to module `classifier`";
    let expected = [
        format!("macro `len` in module `consumer`, called in function `own_macro`, uses {rest}"),
        format!("macro `len` in module `consumer`, called in function `nested`, uses {rest}"),
        format!("function `of_body` in the crate root uses {rest} (in the expansion of `text!`)"),
        format!("function `argument` in the crate root uses {rest}"),
    ];
    let mut found = messages(&output, src, "SEALED");
    // In the order of the lines.
    found.sort_by_key(|message| expected.iter().position(|one| one == message));
    assert_eq!(found, expected, "{output}");
}

/// A field that is selected by its position is used by the module that writes the parentheses, not
/// by that of the part in its place.
#[test]
fn a_field_by_position_is_used_by_the_module_of_the_parentheses() {
    let program = |owner: &str, user: &str| {
        format!(
            "mod ast {{
    pub struct Pair(pub u32, pub u32);
    pub struct Attr {{ pub text: u32, pub line: u32 }}
}}
#[seal_fields(crate::ast::Pair::0, crate::ast::Attr::text)]
mod owner {{
    {owner}
}}
mod user {{
    {user}
}}"
        )
    };
    let bound = "pub fn f(a: crate::ast::Pair) -> u32 { crate::owner::first!(a, x, x) }";
    check_all(&[
        (
            "position-pattern",
            program(
                "macro_rules! first { ($a:expr, $p:pat, $v:expr) => {{ let crate::ast::Pair($p, _) = $a; $v }}; }
    pub(crate) use first;",
                bound,
            ),
        ),
        (
            "position-ident",
            program(
                "macro_rules! first { ($a:expr, $x:ident) => {{ let crate::ast::Pair($x, _) = $a; $x }}; }
    pub(crate) use first;",
                "pub fn f(a: crate::ast::Pair) -> u32 { crate::owner::first!(a, x) }",
            ),
        ),
        (
            "position-assignee",
            program(
                "macro_rules! put { ($a:expr, $x:ident) => { crate::ast::Pair($x, _) = $a; }; }
    pub(crate) use put;",
                "pub fn f(a: crate::ast::Pair) -> u32 { let mut x = 0; crate::owner::put!(a, x); x }",
            ),
        ),
        (
            "position-path",
            program(
                "macro_rules! first { ($a:expr, $s:path, $p:pat, $v:expr) => {{ let $s($p, _) = $a; $v }}; }
    pub(crate) use first;",
                "pub fn f(a: crate::ast::Pair) -> u32 { crate::owner::first!(a, crate::ast::Pair, x, x) }",
            ),
        ),
        (
            "position-named",
            program(
                "macro_rules! first { ($a:expr, $p:pat, $v:expr) => {{ let crate::ast::Attr { text: $p, .. } = $a; $v }}; }
    pub(crate) use first;",
                "pub fn f(a: crate::ast::Attr) -> u32 { crate::owner::first!(a, x, x) }",
            ),
        ),
        (
            "position-handed-on",
            program(
                "macro_rules! bind { ($q:pat, $a:expr, $v:expr) => {{ let $q = $a; $v }}; }
    macro_rules! first { ($a:expr, $p:pat, $v:expr) => { crate::owner::bind!(crate::ast::Pair($p, _), $a, $v) }; }
    pub(crate) use {bind, first};",
                bound,
            ),
        ),
        (
            "position-handed-on-as-tokens",
            program(
                "macro_rules! bind { ($a:expr, $v:expr, $($q:tt)*) => {{ let $($q)* = $a; $v }}; }
    macro_rules! first { ($a:expr, $p:ident, $v:expr) => { crate::owner::bind!($a, $v, crate::ast::Pair($p, _)) }; }
    pub(crate) use {bind, first};",
                bound,
            ),
        ),
        (
            "position-generated-macro",
            program(
                "macro_rules! make { ($n:ident) => { macro_rules! $n { ($a:expr, $p:pat, $v:expr) => {{ let crate::ast::Pair($p, _) = $a; $v }}; } }; }
    pub(crate) use make;",
                "pub fn f(a: crate::ast::Pair) -> u32 { crate::owner::make!(first); first!(a, x, x) }",
            ),
        ),
    ]);

    let rest = "the field `Pair::0`, which `#[seal_fields(..)]` restricts to module `owner`";
    // The part is of a macro of the owner, and the parentheses are not.
    let part = program(
        "macro_rules! small { () => { 0..=9 }; }
    pub(crate) use small;",
        "pub fn f(a: crate::ast::Pair) -> bool { match a { crate::ast::Pair(crate::owner::small!(), _) => true, _ => false } } // SEALED",
    );
    // The part is an argument of the call, and the parentheses are of its macro.
    let parentheses = program(
        "",
        "macro_rules! first { ($a:expr, $x:ident) => {{ let crate::ast::Pair($x, _) = $a; $x }}; }
    pub fn f(a: crate::ast::Pair) -> u32 { first!(a, x) } // SEALED",
    );
    // The macro of the owner only passes on the pattern that the call has.
    let passed_on = program(
        "macro_rules! bind { ($q:pat, $a:expr, $v:expr) => {{ let $q = $a; $v }}; }
    pub(crate) use bind;",
        "pub fn f(a: crate::ast::Pair) -> u32 { crate::owner::bind!(crate::ast::Pair(x, _), a, x) } // SEALED",
    );
    for (name, src, message) in [
        (
            "position-passed-on",
            passed_on,
            format!("function `f` in module `user` uses {rest}"),
        ),
        (
            "position-part-of-owner",
            part,
            format!("function `f` in module `user` uses {rest}"),
        ),
        (
            "position-parentheses-of-a-macro",
            parentheses,
            format!("macro `first` in module `user`, called in function `f`, uses {rest}"),
        ),
    ] {
        let src = format!("{src}\nfn main() {{}}\n");
        let output = check(name, &src);
        assert_eq!(messages(&output, &src, "SEALED"), [message], "{output}");
    }
}

/// No rule is checked at a call outside every body, contract and value, so the rules of the macros
/// that it leads to are read where they are written.
#[test]
fn the_rules_of_a_macro_are_read_if_a_call_outside_the_code_leads_to_them() {
    const TEXT: &str = "mod ast {
    pub struct Attr { pub text: u32 }
    pub struct Note { pub text: u32 }
    pub const ATTR: Attr = Attr { text: 3 };
}
#[seal_fields(crate::ast::Attr::text)]
mod owner {}
macro_rules! text { ($a:expr) => { $a.text }; } // UNSURE
fn g(n: &ast::Note) -> u32 { text!(n) }
";
    let outside = [
        (
            "outside-field",
            "struct Buf { all: [u8; text!(crate::ast::ATTR) as usize] }",
        ),
        (
            "outside-discriminant",
            "enum E { A = text!(crate::ast::ATTR) as isize }",
        ),
        (
            "outside-parameter",
            "fn h(all: [u8; text!(crate::ast::ATTR) as usize]) {}",
        ),
        (
            "outside-where",
            "fn h() where [u8; text!(crate::ast::ATTR) as usize]: Sized {}",
        ),
        (
            "outside-method",
            "struct S; impl S { fn h(&self, all: [u8; text!(crate::ast::ATTR) as usize]) {} }",
        ),
        (
            "outside-trait-method",
            "trait T { fn h(all: [u8; text!(crate::ast::ATTR) as usize]); }",
        ),
        (
            "outside-const",
            "const C: [u8; text!(crate::ast::ATTR) as usize] = [0; 3];",
        ),
        (
            "outside-associated-const",
            "struct S; impl S { const C: [u8; text!(crate::ast::ATTR) as usize] = [0; 3]; }",
        ),
        (
            "outside-associated-type",
            "trait T { type A; } struct S; impl T for S { type A = [u8; text!(crate::ast::ATTR) as usize]; }",
        ),
        (
            "outside-type-macro",
            "macro_rules! bytes { () => { [u8; text!(crate::ast::ATTR) as usize] }; }\nstruct Buf { all: bytes!() }",
        ),
        (
            "outside-in-a-module",
            "mod inner { struct Buf { all: [u8; text!(crate::ast::ATTR) as usize] } }",
        ),
    ];
    let cases = outside.map(|(name, code)| (name, format!("{TEXT}{code}")));
    check_all(&cases);

    // The calls in bodies and values, and the rules of another macro, are no calls outside of them.
    let inside = "macro_rules! wrap { ($a:expr) => { text!($a) }; }
const N: u32 = text!(&ast::Note { text: 1 });
static M: u32 = wrap!(&ast::Note { text: 1 });
struct S;
impl S { const C: u32 = text!(&ast::Note { text: 1 }); }
trait T {
    const D: u32 = text!(&ast::Note { text: 1 });
    fn h(n: &ast::Note) -> u32 { text!(n) }
}";
    let text = TEXT.replace(" // UNSURE", "");
    check_all(&[("outside-none", format!("{text}{inside}"))]);
}

/// A macro of another module with the same rules is not the one that a call has judged, and a call
/// of which it is not certain which macro it is one of may be of each of its name.
#[test]
fn a_call_judges_its_own_macro_and_an_uncertain_one_none() {
    const AST: &str = "mod ast {
    pub struct Attr { pub text: u32 }
    pub struct Note { pub text: u32 }
}
#[seal_fields(crate::ast::Attr::text)]
mod owner {}
";
    check_all(&[
        (
            "definition-of-another-module",
            format!(
                "{AST}mod a {{
    macro_rules! text {{ ($a:expr) => {{ $a.text }}; }}
    pub fn f(a: &crate::ast::Note) -> u32 {{ text!(a) }}
}}
mod b {{
    macro_rules! text {{ ($a:expr) => {{ $a.text }}; }} // UNSURE
}}"
            ),
        ),
        (
            "uncertain-macro",
            format!(
                "{AST}mod a {{
    macro_rules! text {{ ($a:expr) => {{ $a.text }}; }} // UNSURE
    pub(crate) use text;
    pub fn f(a: &crate::ast::Note) -> u32 {{ text!(a) }}
}}
mod b {{
    use crate::a::text;
    pub fn f(a: &crate::ast::Note) -> u32 {{ text!(a) }}
}}
mod c {{
    macro_rules! text {{ ($a:expr) => {{ 0 }}; }}
}}"
            ),
        ),
    ]);
}

/// The rules of a macro are read where it is defined only if no call tells what they do.
#[test]
fn the_rules_of_a_macro_are_read_where_they_are_not_judged_at_a_call() {
    // A call with more code than is put in its place is not expanded.
    let long = "x".repeat(60_000);
    check_all(&[
        (
            "rules-not-called",
            format!(
                "{TWO_ORDERS}
macro_rules! never {{ ($e:expr) => {{ $e.total }}; }} // UNSURE
macro_rules! one {{
    (a $e:expr) => {{ $e.total }};
    (b $e:expr) => {{ $e.total }}; // UNSURE
}}
fn f(order: &other::Order) -> u32 {{
    macro_rules! own {{
        (a $e:expr) => {{ $e.total }};
        (b $e:expr) => {{ $e.total }}; // UNSURE
    }}
    one!(a order) + own!(a order)
}}"
            ),
        ),
        // The function that the call generates is not checked here.
        (
            "rules-called-in-a-module",
            format!(
                "{TWO_ORDERS}
macro_rules! total {{ ($e:expr) => {{ $e.total }}; }} // UNSURE
macro_rules! make {{ ($n:ident) => {{ fn $n(order: &other::Order) -> u32 {{ total!(order) }} }}; }}
make!(made);
fn f(order: &other::Order) -> u32 {{ total!(order) + made(order) }}"
            ),
        ),
        (
            "rules-called-in-an-impl",
            format!(
                "{TWO_ORDERS}
macro_rules! make {{ ($n:ident) => {{ fn $n(order: &other::Order) -> u32 {{ order.total }} }}; }} // UNSURE
struct S;
impl S {{ make!(made); }}
fn f(order: &other::Order) -> u32 {{ S::made(order) }}"
            ),
        ),
        (
            "rules-not-expanded",
            format!(
                "{TWO_ORDERS}
macro_rules! total {{ ($e:expr) => {{ $e.total }}; }} // UNSURE
macro_rules! long {{ ($e:expr) => {{ {{ let _ = \"{long}\"; total!($e) }} }}; }}
fn f(order: &other::Order) -> u32 {{
    macro_rules! own {{ ($e:expr) => {{ $e.total }}; }} // UNSURE
    macro_rules! long_own {{ ($e:expr) => {{ {{ let _ = \"{long}\"; own!($e) }} }}; }}
    total!(order) + long!(order) + own!(order) + long_own!(order)
}}"
            ),
        ),
    ]);
}

#[test]
fn checks_a_module_in_a_separate_file() {
    let consumer = "use super::ast::Attr;\n\npub fn f(a: &Attr) -> usize {\n    a.text.len()\n}\n";
    let main =
        "mod ast;\n#[seal_fields(Attr::text)]\nmod classifier;\nmod consumer;\nfn main() {}\n";
    let dir = write_files(
        "files",
        &[
            ("main.rsfx", main),
            ("ast.rsfx", "pub struct Attr { pub text: String }\n"),
            ("classifier.rsfx", &consumer.replace("fn f", "fn g")),
            ("consumer.rsfx", consumer),
        ],
    );
    let (ok, output) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(!ok, "{output}");
    assert!(output.contains("error[E0412] consumer.rsfx:4:"), "{output}");
    assert_eq!(output.matches("E0412").count(), 1, "{output}");
}

#[test]
fn rejects_invalid_seal_fields_arguments() {
    let program_with = |attr: &str| {
        format!(
            "mod ast {{\n    pub struct Attr {{ pub text: String }}\n    pub enum Kind {{ A }}\n}}\n{attr}\nmod seals {{\n    use super::ast::{{Attr, Kind}};\n}}\nmod user {{\n    pub fn f(a: &super::ast::Attr) -> usize {{ a.text.len() }}\n}}\nfn main() {{}}\n"
        )
    };
    let cases = [
        ("#[seal_fields]", "names no field"),
        ("#[seal_fields()]", "names no field"),
        ("#[seal_fields(text)]", "malformed"),
        ("#[seal_fields(Attr.text)]", "malformed"),
        ("#[seal_fields(Attr::txt)]", "has no field `txt`"),
        (
            "#[seal_fields(Atr::text)]",
            "`Atr` does not resolve to a struct",
        ),
        ("#[seal_fields(Kind::A)]", "`Kind` is not a struct"),
    ];
    for (at, (attr, why)) in cases.into_iter().enumerate() {
        let dir = write_files(
            &format!("names_{at}"),
            &[("main.rsfx", &program_with(attr))],
        );
        let (ok, output) = rsfx(&dir, &["check", "main.rsfx"]);
        assert!(!ok && output.contains(why), "{attr}: {output}");
        assert_eq!(lines_of(&output, "E0413").len(), 1, "{attr}: {output}");
        assert!(!output.contains("E0412"), "{attr}: {output}");
    }
    // A valid attribute does not suppress the error of an invalid one.
    let both = program_with("#[seal_fields(Attr::text)]\n#[seal_fields()]");
    let dir = write_files("names_both", &[("main.rsfx", &both)]);
    let (_, output) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(
        output.contains("E0413") && output.contains("E0412"),
        "{output}"
    );
}

#[test]
fn field_can_be_sealed_by_only_one_module() {
    let src = r#"
mod ast { pub struct Attr { pub text: String } }
#[seal_fields(crate::ast::Attr::text)]
#[seal_fields(crate::ast::Attr::text)]
mod outer {
    #[seal_fields(crate::ast::Attr::text)]
    mod inner {}
}
fn f(a: &ast::Attr) -> usize { a.text.len() }
fn main() {}
"#;
    let dir = write_files("contested", &[("main.rsfx", src)]);
    let (ok, output) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(!ok, "{output}");
    assert!(
        output.contains("modules `outer` and `outer::inner` both seal `Attr::text`"),
        "{output}"
    );
    assert_eq!(output.matches("E0413").count(), 1, "{output}");
    assert!(!output.contains("E0412"), "{output}");
}

#[test]
fn seal_fields_is_allowed_only_on_modules() {
    let src = "#[seal_fields(Attr::text)]\npub struct Attr { pub text: String }\n#[seal_fields(Attr::text)]\nfn f() {}\n#[seal_fields(Attr::text)]\nimpl Attr {\n    fn g(&self) {}\n}\nfn main() { f() }\n";
    let dir = write_files("misplaced", &[("main.rsfx", src)]);
    let (ok, output) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(!ok, "{output}");
    assert_eq!(lines_of(&output, "E0413"), [1, 3, 5], "{output}");
}

#[test]
fn attribute_is_stripped_from_generated_code() {
    let dir = write_files("emitted", &[("main.rsfx", &with_ast(""))]);
    for emit in ["emit-rust", "emit-verus", "emit-test"] {
        let (ok, output) = rsfx(&dir, &[emit, "main.rsfx"]);
        assert!(ok && !output.contains("seal_fields"), "{emit}: {output}");
    }
}

/// The struct behind a `type` alias may be visible in fewer places than the alias that a glob
/// imports.
#[test]
fn type_alias_from_a_glob_resolves_to_a_struct_the_glob_cannot_see() {
    let src = "mod m {
    #[seal_fields(T::id)]
    mod i {
        pub struct T { pub id: u64 }
        pub(super) use self::T as U;
    }
    pub type D = i::U;
}
use m::*;
fn read(t: &D) -> u64 { t.id } // SEALED
fn main() {}
";
    check("type-behind-a-glob", src);
}

#[test]
fn glob_in_a_function_does_not_import_a_private_use() {
    let src = "#[seal_fields(T::id)]
mod z {
    pub struct T { pub id: u64 }
}
mod o {
    pub struct T { pub id: u64 }
}
mod m { use crate::z::T; }
fn read(x: o::T) -> u64 {
    use m::*;
    use o::*;
    let T { id } = x;
    id
}
fn main() {}
";
    check("glob-private-use", src);
}

/// Two structs of one name, of which the field of `order::Order` is sealed.
const TWO_ORDERS: &str = "
#[seal_fields(Order::total)]
mod order {
    pub struct Order { pub total: u32 }
    impl Order { pub fn new() -> Self { Order { total: 1 } } }
}
mod other {
    pub struct Order { pub total: u32 }
    impl Order { pub fn new() -> Self { Order { total: 1 } } }
}
";

/// Checks each program, which has a name, as [`check`] does.
fn check_all(cases: &[(&str, String)]) {
    for (name, src) in cases {
        check(name, &format!("{src}\nfn main() {{}}\n"));
    }
}

#[test]
fn a_use_applies_in_its_block_only() {
    let with = |code: &str| format!("{TWO_ORDERS}{code}");
    check_all(&[
        (
            "scope-inner-use",
            with(
                "use other::Order;
fn total() -> u32 {
    { use order::Order; let _ = Order::new(); }
    let order = Order { total: 2 };
    let Order { total } = Order::new();
    let assigned;
    Order { total: assigned } = Order::new();
    let is_large = matches!(Order::new(), Order { total } if total > 0);
    order.total + total + assigned + u32::from(is_large)
}",
            ),
        ),
        (
            "scope-inner-use-of-another",
            with(
                "use order::Order;
fn total() -> u32 {
    { use other::Order; let _ = Order::new(); }
    let order = Order { total: 2 };
    let Order { total } = Order::new(); // SEALED
    let assigned;
    Order { total: assigned } = Order::new(); // SEALED
    order.total // SEALED
        + total + assigned
}",
            ),
        ),
        (
            "scope-same-and-enclosing-block",
            with(
                "fn total() -> u32 {
    use order::Order;
    let Order { total } = Order::new(); // SEALED
    { let Order { total: inner } = Order::new(); total + inner } // SEALED
}",
            ),
        ),
        (
            "scope-mod",
            with(
                "use other::Order;
fn total() -> u32 {
    mod inner {
        use crate::order::Order;
        pub fn f() -> u32 {
            let Order { total } = Order::new(); // SEALED
            total
        }
    }
    let Order { total } = Order::new();
    inner::f() + total
}",
            ),
        ),
        (
            "scope-alias",
            with(
                "fn total() -> u32 {
    type O = order::Order;
    let O { total } = O::new(); // SEALED
    total
}",
            ),
        ),
        // The parameters are outside of the body.
        (
            "scope-parameter",
            with(
                "use order::Order;
fn total(Order { total }: Order) -> u32 { // SEALED
    use other::Order;
    let Order { total: own } = Order::new();
    total + own
}",
            ),
        ),
        (
            "scope-tuple-struct",
            "mod ast { pub struct Pair(pub u32, pub u32); }
mod other { pub struct Pair(pub u32, pub u32); }
#[seal_fields(crate::ast::Pair::0)]
mod reader {}
use other::Pair;
fn f() -> u32 {
    { use ast::Pair; let _ = Pair(1, 2); }
    let Pair(a, _) = Pair(1, 2);
    { use ast::Pair; let Pair(b, ..) = Pair(1, 2); a + b } // SEALED
}"
            .to_string(),
        ),
        // A position after the `..` depends on the number of fields.
        (
            "scope-tuple-struct-from-the-end",
            "mod ast { pub struct Triple(pub u32, pub u32, pub u32); }
#[seal_fields(crate::ast::Triple::0)]
mod reader {}
fn f() -> u32 {
    use ast::Triple;
    let Triple(.., a, _) = Triple(1, 2, 3);
    let Triple(.., b, _, _) = Triple(1, 2, 3); // SEALED
    a + b
}"
            .to_string(),
        ),
        // `rsfx` does not know which names the glob of another crate imports.
        (
            "scope-glob-of-another-crate",
            "mod own { pub struct Wrapping(pub u8); }
#[seal_fields(crate::own::Wrapping::0)]
mod reader {}
fn f(value: std::num::Wrapping<u8>) -> u8 {
    use std::num::*;
    let Wrapping(n) = value; // UNSURE
    n
}"
            .to_string(),
        ),
    ]);
}

#[test]
fn a_type_of_a_body_has_no_sealed_field() {
    let with = |code: &str| format!("{TWO_ORDERS}{code}");
    let seal = "mod ast { pub struct Attr { pub text: u32 } pub struct Pair(pub u32, pub u32); }
#[seal_fields(crate::ast::Attr::text, crate::ast::Pair::0)]
mod reader {}
";
    check_all(&[
        (
            "body-struct",
            with(
                "use order::Order;
fn total() -> u32 {
    let _ = Order::new();
    struct Holds { order: Order }
    {
        struct Order { total: u32 }
        fn get(o: &Order) -> u32 { o.total }
        let o = Order { total: 2 };
        let Order { total } = Order { total: 2 };
        o.total + total + get(&o)
    }
}",
            ),
        ),
        (
            "body-struct-in-the-value",
            with("fn total() -> u32 { { struct Order { total: u32 } Order { total: 2 } }.total }"),
        ),
        (
            "body-tuple-struct",
            format!(
                "{seal}fn f() -> u32 {{ struct Pair(u32, u32); let p = Pair(1, 2); let Pair(a, _) = Pair(1, 2); a + p.0 + p.1 }}"
            ),
        ),
        (
            "body-variant",
            format!(
                "{seal}fn f() -> u32 {{
    enum K {{ Attr {{ text: u32 }} }}
    use K::Attr;
    let Attr {{ text }} = K::Attr {{ text: 1 }};
    text
}}"
            ),
        ),
        // The field is that of the target.
        (
            "body-struct-with-deref",
            format!(
                "{seal}fn f() -> u32 {{
    struct Lent(ast::Attr);
    impl std::ops::Deref for Lent {{ type Target = ast::Attr; fn deref(&self) -> &ast::Attr {{ &self.0 }} }}
    let lent = Lent(ast::Attr {{ text: 1 }});
    lent.text // UNSURE
}}"
            ),
        ),
    ]);
}

#[test]
fn self_is_the_type_of_the_impl_in_a_body() {
    let seal = "mod ast { pub struct Attr { pub text: u32 } }
#[seal_fields(crate::ast::Attr::text)]
mod classifier {}
";
    check_all(&[
        (
            "self-of-a-body-struct",
            format!(
                "{seal}impl ast::Attr {{
    pub fn f(&self) -> u32 {{
        struct L {{ text: u32 }}
        impl L {{ fn g(&self) -> u32 {{ let Self {{ text }} = self; *text }} }}
        let Self {{ text }} = self; // SEALED
        L {{ text: *text }}.g()
    }}
}}"
            ),
        ),
        (
            "self-of-a-sealed-struct",
            format!(
                "{seal}fn f() -> u32 {{
    trait G {{ fn g(&self) -> u32; }}
    impl G for ast::Attr {{
        fn g(&self) -> u32 {{
            let Self {{ text }} = self; // SEALED
            *text
        }}
    }}
    ast::Attr {{ text: 1 }}.g()
}}"
            ),
        ),
    ]);
    // `Self` in a trait is any type that implements it, and not `Attr`. `rustc` rejects the pattern.
    let src = format!(
        "{seal}impl ast::Attr {{
    pub fn f(&self) {{
        trait G: Sized {{ fn g(self) {{ let Self {{ text }} = self; }} }}
    }}
}}
fn main() {{}}
"
    );
    let dir = write_files("self-of-a-trait", &[("main.rsfx", &src)]);
    let (_, output) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(output.contains("error[E0071]"), "{output}");
    assert!(!output.contains("E0412"), "{output}");
}

/// The text of an attribute and that of a note, with the first one sealed.
const ATTR_AND_NOTE: &str = "
mod ast {
    pub struct Attr { pub text: String }
    pub struct Note { pub text: String }
}

#[seal_fields(crate::ast::Attr::text)]
mod classifier {}
";

/// The field is read of what a call returns. The calls combine the way of the call, the `impl` that
/// it leads to, and whether the type of the receiver is known: `black_box` hides it.
/// `Behind::behind(&x)` of an `Outer` is an error of `rustc`. `KNOWN` marks the lines where the type
/// of the value is known.
const RETURNED: &str = r#"
use ast::{Attr, Note};
use std::hint::black_box;

pub struct Plain;
pub struct Inherits;
pub struct Blanketed;
pub struct Held;
pub struct Inner;
pub struct Outer(Inner);

impl std::ops::Deref for Outer {
    type Target = Inner;
    fn deref(&self) -> &Inner { &self.0 }
}

fn made() -> Made { Made { text: String::new() } }

pub trait Direct { fn direct(&self) -> Made; }
impl Direct for Plain { fn direct(&self) -> Made { made() } }

pub trait Defaulted { fn defaulted(&self) -> Made { made() } }
impl Defaulted for Inherits {}

pub trait Blanket { fn blanket(&self) -> Made; }
impl<T> Blanket for T { fn blanket(&self) -> Made { made() } }

pub trait Added { fn added(&self) -> Made; }
impl Added for Option<Held> { fn added(&self) -> Made { made() } }

pub trait Numbered { fn numbered(&self) -> Made; }
impl Numbered for u32 { fn numbered(&self) -> Made { made() } }

pub trait Behind { fn behind(&self) -> Made; }
impl Behind for Inner { fn behind(&self) -> Made { made() } }

pub trait Marker {}
impl Marker for u32 {}
pub trait Bounded { fn bounded(&self) -> Made; }
impl<T: Marker> Bounded for T { fn bounded(&self) -> Made { made() } }

// The type of the receiver is known.
pub fn method_direct(x: Plain) -> usize { x.direct().text.len() } // KNOWN
pub fn path_direct(x: Plain) -> usize { Direct::direct(&x).text.len() } // KNOWN
pub fn qualified_direct(x: Plain) -> usize { <Plain as Direct>::direct(&x).text.len() } // KNOWN
pub fn bound_direct<T: Direct>(x: T) -> usize { T::direct(&x).text.len() } // KNOWN

pub fn method_defaulted(x: Inherits) -> usize { x.defaulted().text.len() } // KNOWN
pub fn path_defaulted(x: Inherits) -> usize { Defaulted::defaulted(&x).text.len() } // KNOWN
pub fn qualified_defaulted(x: Inherits) -> usize { <Inherits as Defaulted>::defaulted(&x).text.len() } // KNOWN
pub fn bound_defaulted<T: Defaulted>(x: T) -> usize { T::defaulted(&x).text.len() } // KNOWN

pub fn method_blanket(x: Blanketed) -> usize { x.blanket().text.len() } // KNOWN
pub fn path_blanket(x: Blanketed) -> usize { Blanket::blanket(&x).text.len() } // KNOWN
pub fn qualified_blanket(x: Blanketed) -> usize { <Blanketed as Blanket>::blanket(&x).text.len() } // KNOWN
pub fn bound_blanket<T: Blanket>(x: T) -> usize { T::blanket(&x).text.len() } // KNOWN

pub fn method_added(x: Option<Held>) -> usize { x.added().text.len() } // KNOWN
pub fn path_added(x: Option<Held>) -> usize { Added::added(&x).text.len() } // KNOWN
pub fn qualified_added(x: Option<Held>) -> usize { <Option<Held> as Added>::added(&x).text.len() } // KNOWN
pub fn bound_added<T: Added>(x: T) -> usize { T::added(&x).text.len() } // KNOWN

pub fn method_behind(x: Outer) -> usize { x.behind().text.len() } // KNOWN
pub fn path_behind(x: Inner) -> usize { Behind::behind(&x).text.len() } // KNOWN
pub fn qualified_behind(x: Outer) -> usize { <Inner as Behind>::behind(&x).text.len() } // KNOWN
pub fn bound_behind<T: Behind>(x: T) -> usize { T::behind(&x).text.len() } // KNOWN

pub fn method_numbered() -> usize { 7u32.numbered().text.len() } // KNOWN

// The bound of the `impl` is not one that `rsfx` knows `u32` to satisfy.
pub fn path_bounded_unsure() -> usize { Bounded::bounded(&7u32).text.len() } // KNOWN
pub fn method_bounded_unsure() -> usize { 7u32.bounded().text.len() } // UNSURE

// The type of the receiver is not known: a method call does not tell what it leads to.
pub fn unknown_method_direct(x: Plain) -> usize { let x = black_box(x); x.direct().text.len() } // UNSURE
pub fn unknown_method_defaulted(x: Inherits) -> usize { let x = black_box(x); x.defaulted().text.len() } // UNSURE
pub fn unknown_method_blanket(x: Blanketed) -> usize { let x = black_box(x); x.blanket().text.len() } // UNSURE
pub fn unknown_method_added(x: Option<Held>) -> usize { let x = black_box(x); x.added().text.len() } // UNSURE
pub fn unknown_method_behind(x: Outer) -> usize { let x = black_box(x); x.behind().text.len() } // UNSURE

// A path through a trait of the program does.
pub fn unknown_path_direct(x: Plain) -> usize { let x = black_box(x); Direct::direct(&x).text.len() } // KNOWN
pub fn unknown_path_defaulted(x: Inherits) -> usize { let x = black_box(x); Defaulted::defaulted(&x).text.len() } // KNOWN
pub fn unknown_path_blanket(x: Blanketed) -> usize { let x = black_box(x); Blanket::blanket(&x).text.len() } // KNOWN
pub fn unknown_path_added(x: Option<Held>) -> usize { let x = black_box(x); Added::added(&x).text.len() } // KNOWN
pub fn unknown_path_behind(x: Inner) -> usize { let x = black_box(x); Behind::behind(&x).text.len() } // KNOWN

pub fn unknown_qualified_direct(x: Plain) -> usize { let x = black_box(x); <Plain as Direct>::direct(&x).text.len() } // KNOWN
pub fn unknown_qualified_added(x: Option<Held>) -> usize { let x = black_box(x); <Option<Held> as Added>::added(&x).text.len() } // KNOWN
pub fn unknown_qualified_behind(x: Outer) -> usize { let x = black_box(x); <Inner as Behind>::behind(&x).text.len() } // KNOWN

pub fn unknown_bound_direct<T: Direct>(x: T) -> usize { let x = black_box(x); T::direct(&x).text.len() } // KNOWN
pub fn unknown_bound_added<T: Added>(x: T) -> usize { let x = black_box(x); T::added(&x).text.len() } // KNOWN
"#;

#[test]
fn the_field_of_what_a_call_returns_is_checked() {
    let returning = |made: &str, mark: &str| {
        let code = RETURNED.replace("Made", made).replace("KNOWN", mark);
        format!("{ATTR_AND_NOTE}{code}")
    };
    check_all(&[
        ("returns-the-sealed-struct", returning("Attr", "SEALED")),
        ("returns-another-struct", returning("Note", "OTHER")),
    ]);
}

/// A method of the type itself is not certain to be missing, so the one of what it dereferences to
/// is not the one that is told. `rustc` calls that of the trait.
#[test]
fn a_method_that_the_type_may_have_hides_that_of_its_deref_target() {
    let code = r#"
use ast::{Attr, Note};

pub struct Inner;
impl Inner {
    pub fn code(&self) -> Attr { Attr { text: String::new() } }
}
pub struct Outer(pub Inner);
impl std::ops::Deref for Outer {
    type Target = Inner;
    fn deref(&self) -> &Inner { &self.0 }
}

pub trait Code { fn code(&self) -> Note; }
impl<T: Send> Code for T { fn code(&self) -> Note { Note { text: String::new() } } }

pub fn uncertain(x: Outer) -> usize { x.code().text.len() } // UNSURE
"#;
    check_all(&[("may-have-a-method", format!("{ATTR_AND_NOTE}{code}"))]);
}

#[test]
fn a_function_that_a_macro_generates_in_a_module_tells_what_it_returns() {
    let code = r#"
mod consumer {
    use super::ast::{Attr, Note};

    pub struct Maker;

    macro_rules! function {
        ($name:ident, $made:ident) => {
            pub fn $name() -> $made { $made { text: String::new() } }
        };
    }
    macro_rules! method {
        ($name:ident, $made:ident) => {
            impl Maker {
                pub fn $name(&self) -> $made { $made { text: String::new() } }
            }
        };
    }
    function!(attr, Attr);
    function!(note, Note);
    method!(own_attr, Attr);
    method!(own_note, Note);

    pub fn sealed() -> usize { attr().text.len() } // SEALED
    pub fn other() -> usize { note().text.len() }
    pub fn sealed_method(m: Maker) -> usize { m.own_attr().text.len() } // SEALED
    pub fn other_method(m: Maker) -> usize { m.own_note().text.len() }
}
"#;
    check_all(&[("macro-made-function", format!("{ATTR_AND_NOTE}{code}"))]);
}

/// Where a call may lead to functions that a macro call generates beside the written ones, and they
/// return different types, the written ones tell the type.
#[test]
fn an_impl_that_a_macro_generates_takes_no_known_type_away() {
    let code = r#"
use ast::{Attr, Note};
use std::hint::black_box;
use std::marker::PhantomData;

pub struct Left;
pub struct Right;
pub struct Holder<T>(PhantomData<T>);

fn made() -> Attr { Attr { text: String::new() } }
fn note() -> Note { Note { text: String::new() } }
fn holder() -> Holder<u8> { Holder(PhantomData) }

pub trait Split { type Out; fn split(&self) -> Self::Out; }
impl Split for Left { type Out = Attr; fn split(&self) -> Attr { made() } }

pub trait Make { type Out; fn make(&self) -> Self::Out; }
impl Make for Left { type Out = Attr; fn make(&self) -> Attr { made() } }

impl Holder<u8> { pub fn held(&self) -> Attr { made() } }

pub trait Same { fn same(&self) -> Self; }
impl Same for Attr { fn same(&self) -> Self { made() } }

macro_rules! for_note {
    () => {
        impl Split for Right { type Out = Note; fn split(&self) -> Note { note() } }
        impl Make for Right { type Out = Note; fn make(&self) -> Note { note() } }
        impl Holder<u16> { pub fn held(&self) -> Note { note() } }
        impl Same for Note { fn same(&self) -> Self { note() } }
    };
}
for_note!();

pub fn through_the_trait() -> usize {
    let x = black_box(Left);
    Split::split(&x).text.len() // SEALED
}
pub fn by_a_bound<T: Make<Out = Attr>>(t: T) -> usize { t.make().text.len() } // SEALED
pub fn unknown_argument() -> usize {
    let h: Holder<_> = holder();
    h.held().text.len() // SEALED
}
pub fn sealed_value() -> usize {
    let x = black_box(made());
    Same::same(&x).text.len() // SEALED
}
// `rustc` calls the function for a `Note`, which `rsfx` does not tell from the one above.
pub fn other_value() -> usize {
    let x = black_box(note());
    Same::same(&x).text.len() // SEALED
}
"#;
    check_all(&[("macro-made-impl", format!("{ATTR_AND_NOTE}{code}"))]);
}

/// Where it is not known what `Self` is, an `impl` that a macro call generates does not make its
/// type the likely one: here `Self` is a `Note`, whose `Default` is derived.
#[test]
fn a_generated_impl_alone_does_not_tell_what_self_is() {
    let src = r#"
mod ast {
    pub struct Attr { pub text: String }
    #[derive(Default)]
    pub struct Note { pub text: String }
    macro_rules! defaulted {
        ($t:ident) => {
            impl Default for $t { fn default() -> Self { $t { text: String::new() } } }
        };
    }
    defaulted!(Attr);
}

#[seal_fields(crate::ast::Attr::text)]
mod classifier {}

use ast::Note;

fn read(_: &Note) {}

pub fn only_generated() -> usize {
    let value = Default::default();
    read(&value);
    value.text.len() // UNSURE
}
"#;
    check_all(&[("generated-impl-alone", src.to_string())]);
}

/// The type behind a bound is any that implements the trait, and mostly not the one of the program
/// with an `impl` that a macro call generates: here each value is a `Note` of a type of the standard
/// library.
#[test]
fn a_generated_impl_does_not_tell_what_a_bound_gives() {
    let src = r#"
mod ast {
    pub struct Attr { pub text: u32 }
    pub struct Note { pub text: u32 }
}

#[seal_fields(crate::ast::Attr::text)]
mod classifier {}

use ast::{Attr, Note};
use std::borrow::Borrow;
use std::ops::{Deref, Index};

static ATTR: Attr = Attr { text: 1 };
pub struct W;

pub trait Make { type Out; fn make(&self) -> Self::Out; }
pub trait Flat { fn flatten(self) -> Option<Attr>; }

macro_rules! for_attr {
    () => {
        impl AsRef<Attr> for W { fn as_ref(&self) -> &Attr { &ATTR } }
        impl Borrow<Attr> for W { fn borrow(&self) -> &Attr { &ATTR } }
        impl Into<Attr> for W { fn into(self) -> Attr { Attr { text: 1 } } } // UNSURE
        impl Deref for W { type Target = Attr; fn deref(&self) -> &Attr { &ATTR } }
        impl Index<usize> for W { type Output = Attr; fn index(&self, _: usize) -> &Attr { &ATTR } }
        impl Iterator for W { type Item = Attr; fn next(&mut self) -> Option<Attr> { None } }
        impl Make for W { type Out = Attr; fn make(&self) -> Attr { Attr { text: 1 } } } // UNSURE
        impl Flat for Option<u8> { fn flatten(self) -> Option<Attr> { None } }
    };
}
for_attr!();

pub fn as_ref_method<T: AsRef<Note>>(t: T) -> u32 { t.as_ref().text } // UNSURE
pub fn as_ref_trait<T: AsRef<Note>>(t: T) -> u32 { AsRef::as_ref(&t).text } // UNSURE
pub fn as_ref_param<T: AsRef<Note>>(t: T) -> u32 { T::as_ref(&t).text } // UNSURE
pub fn as_ref_impl(t: impl AsRef<Note>) -> u32 { t.as_ref().text } // UNSURE
pub fn as_ref_dyn(t: &dyn AsRef<Note>) -> u32 { t.as_ref().text } // UNSURE
pub fn borrow_method<T: Borrow<Note>>(t: T) -> u32 { t.borrow().text } // UNSURE
pub fn borrow_param<T: Borrow<Note>>(t: T) -> u32 { T::borrow(&t).text } // UNSURE
pub fn into_method<T: Into<Note>>(t: T) -> u32 { t.into().text } // UNSURE
pub fn into_param<T: Into<Note>>(t: T) -> u32 { T::into(t).text } // UNSURE
pub fn into_impl(t: impl Into<Note>) -> u32 { t.into().text } // UNSURE
pub fn deref_method<T: Deref<Target = Note>>(t: T) -> u32 { t.deref().text } // UNSURE
pub fn deref_param<T: Deref<Target = Note>>(t: T) -> u32 { T::deref(&t).text } // UNSURE
pub fn index_method<T: Index<usize, Output = Note>>(t: T) -> u32 { t.index(0).text } // UNSURE
pub fn next_param<T: Iterator<Item = Note>>(mut t: T) -> u32 { T::next(&mut t).unwrap().text } // UNSURE
pub fn next_trait<T: Iterator<Item = Note>>(mut t: T) -> u32 { Iterator::next(&mut t).unwrap().text } // UNSURE
pub fn make_method<T: Make<Out = Note>>(t: T) -> u32 { t.make().text } // UNSURE
pub fn make_param<T: Make<Out = Note>>(t: T) -> u32 { T::make(&t).text } // UNSURE
pub fn flatten_path(x: Option<Option<Note>>) -> u32 {
    let x = std::hint::black_box(x);
    Option::flatten(x).unwrap().text // UNSURE
}

// It is certain which function this leads to.
pub fn of_the_type(w: W) -> u32 { w.make().text } // SEALED
"#;
    check_all(&[("generated-impl-and-bound", src.to_string())]);
}

/// The values of `const`s and the contracts are checked with the types that their calls return.
#[test]
fn a_call_in_a_const_or_a_contract_tells_what_it_returns() {
    let src = r#"
mod ast { pub struct Attr { pub text: &'static str } }

#[seal_fields(crate::ast::Attr::text)]
mod classifier {}

use ast::Attr;

pub struct Inherits;

const fn made() -> Attr { Attr { text: "" } }

pub trait Defaulted { fn defaulted(&self) -> Attr { made() } }
impl Defaulted for Inherits {}

pub const LENGTH: usize = made().text.len(); // SEALED

pub fn by_a_function() -> usize
    requires made().text.is_empty() // SEALED
{
    0
}

pub fn by_a_default_method(x: Inherits) -> usize
    requires x.defaulted().text.is_empty() // SEALED
{
    0
}
"#;
    check_all(&[("const-and-contracts", src.to_string())]);
}
