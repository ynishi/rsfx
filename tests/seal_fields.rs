//! Integration tests for `#[seal_fields(..)]`: what uses a sealed field (`E0412`), what cannot be
//! told (`W0405`), what an attribute may name (`E0413`), and what it leaves in the Rust.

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

/// The lines of `said` with this code, in order.
fn lines_of(said: &str, code: &str) -> Vec<usize> {
    let mut lines: Vec<usize> = said
        .lines()
        .filter(|line| line.contains(&format!("[{code}]")))
        .map(|line| line.split(':').nth(1).unwrap().parse().unwrap())
        .collect();
    lines.sort_unstable();
    lines
}

/// The lines of `src` that end with `// <mark>`.
fn marked(src: &str, mark: &str) -> Vec<usize> {
    let mark = format!("// {mark}");
    let lines = src.lines().enumerate();
    lines
        .filter(|(_, line)| line.trim_end().ends_with(&mark))
        .map(|(at, _)| at + 1)
        .collect()
}

/// `src` is checked, and has what its marks say: `// SEALED` is `E0412`, `// UNSURE` is `W0405`.
fn check(name: &str, src: &str) -> String {
    let dir = write_files(name, &[("main.rsfx", src)]);
    let (ok, said) = rsfx(&dir, &["check", "main.rsfx"]);
    assert_eq!(
        lines_of(&said, "E0412"),
        marked(src, "SEALED"),
        "E0412\n{said}"
    );
    assert_eq!(
        lines_of(&said, "W0405"),
        marked(src, "UNSURE"),
        "W0405\n{said}"
    );
    assert_eq!(ok, marked(src, "SEALED").is_empty(), "{said}");
    said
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
fn the_example_of_the_issue() {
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
    let said = check("issue", src);
    assert!(
        said.contains("function `check` in module `consumer` uses the field `Attr::text`, which `#[seal_fields(..)]` leaves to module `classifier`"),
        "{said}"
    );
}

#[test]
fn every_way_to_use_the_field_of_a_value() {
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
fn a_pattern_uses_what_it_binds() {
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
fn what_is_no_use_of_the_field() {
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
fn all_code_is_looked_at() {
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
            fn f(a: &Attr) -> usize { a.text.len() } // UNSURE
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
fn what_cannot_be_told_is_a_warning() {
    let said = check(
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
    macro_rules! len { ($a:expr) => { $a.text.len() } } // UNSURE
    pub fn own_macro(a: &Attr) -> usize { len!(a) }
    macro_rules! odd { ($($t:tt)*) => { 0 } }
    pub fn unread(a: &Attr) -> usize {
        let _ = a;
        let n: usize = odd!(a => a.text); // UNSURE
        n + odd!(a => Attr { text, .. }) // UNSURE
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
        said.contains("function `deref` in module `consumer` may use the field `Attr::text`, which `#[seal_fields(..)]` leaves to module `classifier`: rsfx cannot tell the type of the value; write it"),
        "{said}"
    );
}

#[test]
fn two_structs_of_one_name_are_told_apart() {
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
fn a_type_of_another_crate_does_not_give_what_one_of_its_name_does() {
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
fn two_types_of_one_name_do_not_lend_each_other_their_fields() {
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
    pub fn field(h: &crate::b::Holds) -> u8 { h.out.status } // UNSURE
    pub fn method(h: &crate::b::Holds) -> u8 { h.get().status } // UNSURE
    pub fn pattern(h: &crate::b::Holds) -> u8 {
        let crate::b::Holds { out } = h;
        out.status // UNSURE
    }
    pub fn tuple(w: crate::b::Wrap) -> u8 {
        let crate::b::Wrap(out) = w;
        out.status // UNSURE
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
fn what_a_trait_of_the_program_gives() {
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
fn a_tuple_struct_of_a_function_is_no_reason_to_stop() {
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
fn what_a_macro_is_given() {
    check(
        "macros",
        &with_ast(
            r#"
    macro_rules! quote { ($($t:tt)*) => { stringify!($($t)*) } }
    macro_rules! made { ($e:expr) => { $e } }
    pub fn quoted() -> usize { quote!(#a.text).len() }
    pub fn given(text: String, a: &Attr) -> usize {
        let one = made!(Attr { text, line: 1 }); // UNSURE
        let two = made!(a.text.len()); // SEALED
        one.line + two
    }
"#,
        ),
    );
}

#[test]
fn a_module_in_a_file_of_its_own() {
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
    let (ok, said) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(!ok, "{said}");
    assert!(said.contains("error[E0412] consumer.rsfx:4:"), "{said}");
    assert_eq!(said.matches("E0412").count(), 1, "{said}");
}

#[test]
fn what_the_attribute_may_name() {
    let of = |attr: &str| {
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
        ("#[seal_fields(Atr::text)]", "`Atr` leads to no struct"),
        ("#[seal_fields(Kind::A)]", "`Kind` is no struct"),
    ];
    for (at, (attr, why)) in cases.into_iter().enumerate() {
        let dir = write_files(&format!("names_{at}"), &[("main.rsfx", &of(attr))]);
        let (ok, said) = rsfx(&dir, &["check", "main.rsfx"]);
        assert!(!ok && said.contains(why), "{attr}: {said}");
        assert_eq!(lines_of(&said, "E0413").len(), 1, "{attr}: {said}");
        assert!(!said.contains("E0412"), "{attr}: {said}");
    }
    // One that is wrong does not hide behind one that is right.
    let both = of("#[seal_fields(Attr::text)]\n#[seal_fields()]");
    let dir = write_files("names_both", &[("main.rsfx", &both)]);
    let (_, said) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(said.contains("E0413") && said.contains("E0412"), "{said}");
}

#[test]
fn a_field_is_left_to_one_module() {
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
    let (ok, said) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(!ok, "{said}");
    assert!(
        said.contains("modules `outer` and `outer::inner` both seal `Attr::text`"),
        "{said}"
    );
    assert_eq!(said.matches("E0413").count(), 1, "{said}");
    assert!(!said.contains("E0412"), "{said}");
}

#[test]
fn it_stands_on_a_module_alone() {
    let src = "#[seal_fields(Attr::text)]\npub struct Attr { pub text: String }\n#[seal_fields(Attr::text)]\nfn f() {}\n#[seal_fields(Attr::text)]\nimpl Attr {\n    fn g(&self) {}\n}\nfn main() { f() }\n";
    let dir = write_files("misplaced", &[("main.rsfx", src)]);
    let (ok, said) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(!ok, "{said}");
    assert_eq!(lines_of(&said, "E0413"), [1, 3, 5], "{said}");
}

#[test]
fn the_attribute_does_not_reach_the_rust() {
    let dir = write_files("emitted", &[("main.rsfx", &with_ast(""))]);
    for emit in ["emit-rust", "emit-verus", "emit-test"] {
        let (ok, said) = rsfx(&dir, &[emit, "main.rsfx"]);
        assert!(ok && !said.contains("seal_fields"), "{emit}: {said}");
    }
}

/// What a `type` leads to may be seen in fewer places than the `type` that a glob brings.
#[test]
fn a_type_behind_a_glob_leads_to_what_the_glob_cannot_see() {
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
fn a_glob_in_a_function_takes_no_private_use_apart() {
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
