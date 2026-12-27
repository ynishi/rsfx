//! A diagnostic names the `.rsfx` file its line is in, whoever found it.

use std::path::Path;
use std::process::Command;

/// What `rsfx <command>` says of a program of these files (the first is its entry).
fn said(name: &str, command: &str, files: &[(&str, &str)]) -> String {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("diagnostics")
        .join(name);
    for (file, text) in files {
        let path = dir.join(file);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(&dir)
        .args(["--work-dir", "work", command, files[0].0])
        .output()
        .unwrap();
    assert!(!out.status.success(), "{name} was accepted");
    let text = [out.stdout, out.stderr].concat();
    String::from_utf8(text).unwrap()
}

const MAIN: &str = "mod low;\n\nfn main() {}\n";

#[test]
fn a_check_of_rsfx_names_the_file() {
    let low = "\nmod inner {\n    pub fn f() { println!(\"x\"); }\n}\n#[linear]\n#[derive(Clone)]\nstruct P;\n";
    let text = said("rsfx", "check", &[("main.rsfx", MAIN), ("low.rsfx", low)]);
    assert!(text.contains("error[E0101] low.rsfx:3: "), "{text}");
    assert!(text.contains("error[E0202] low.rsfx:5: "), "{text}");
}

#[test]
fn an_error_of_rustc_names_the_file_before_inside_and_after_a_module() {
    let low = "pub mod deep;\n\npub fn f() -> u64 {\n    \"low\"\n}\n";
    let deep = "pub fn g() -> u64 { \"deep\" }\n";
    let main =
        "fn a() -> u64 { \"before\" }\nmod low;\nfn b() -> u64 { \"after\" }\nfn main() {}\n";
    let files = [
        ("main.rsfx", main),
        ("low/mod.rsfx", low),
        ("low/deep.rsfx", deep),
    ];
    for command in ["check", "run"] {
        let text = said(&format!("rustc-{command}"), command, &files);
        for place in [
            "main.rsfx:1: ",
            "low/mod.rsfx:4: ",
            "low/deep.rsfx:1: ",
            "main.rsfx:3: ",
        ] {
            assert!(
                text.contains(&format!("error[E0308] {place}")),
                "{command} {place}: {text}"
            );
        }
        assert_eq!(text.lines().count(), 4, "{text}");
    }
}

#[test]
fn a_file_that_cannot_be_read_as_rsfx_is_named() {
    let text = said(
        "parse",
        "check",
        &[("main.rsfx", MAIN), ("low.rsfx", "\nfn f() { let = 1; }\n")],
    );
    assert!(text.contains("low.rsfx: line 2: "), "{text}");
}

#[test]
fn json_has_the_file() {
    let low = "pub fn f() { println!(\"x\"); }\n";
    said("json", "check", &[("main.rsfx", MAIN), ("low.rsfx", low)]);
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(Path::new(env!("CARGO_TARGET_TMPDIR")).join("diagnostics/json"))
        .args(["--work-dir", "work", "check", "main.rsfx", "--json"])
        .output()
        .unwrap();
    let json: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(json["diagnostics"][0]["file"], "low.rsfx");
    assert_eq!(json["diagnostics"][0]["line"], 1);
}

const LOUD: &str = "pub fn f() { println!(\"x\"); }\n";

#[test]
fn a_module_is_looked_for_where_rustc_looks() {
    let main = "mod low;\nmod old;\nmod near { mod by; }\n#[path = \"else/where.rsfx\"]\nmod far;\nfn main() {}\n";
    let files = [
        ("main.rsfx", main),
        ("low.rsfx", "mod deep;\nmod here { mod below; }\n"),
        // Beside `low.rsfx`, and so no module of it.
        ("deep.rsfx", "this is not read"),
        ("low/deep.rsfx", LOUD),
        ("low/here/below.rsfx", LOUD),
        ("old/mod.rsfx", "mod deep;\n"),
        ("old/deep.rsfx", LOUD),
        ("near/by.rsfx", LOUD),
        ("else/where.rsfx", "mod next;\n"),
        ("else/next.rsfx", LOUD),
    ];
    let text = said("places", "check", &files);
    let places = [
        "low/deep",
        "low/here/below",
        "old/deep",
        "near/by",
        "else/next",
    ];
    for place in places {
        assert!(
            text.contains(&format!("error[E0101] {place}.rsfx:1: ")),
            "{place}: {text}"
        );
    }
    assert_eq!(text.lines().count(), places.len(), "{text}");
}

#[test]
fn a_module_that_is_not_found_is_said() {
    let main = "mod low;\nmod twice;\n#[path = \"gone.rsfx\"]\nmod far;\n#[path = \"main.rsfx\"]\nmod me;\nfn main() {}\n";
    let files = [
        ("main.rsfx", main),
        ("low.rsfx", "\nmod deep;\n"),
        ("deep.rsfx", ""),
        ("twice.rsfx", ""),
        ("twice/mod.rsfx", ""),
    ];
    for command in ["check", "run", "test", "verify"] {
        let text = said(&format!("missing-{command}"), command, &files);
        for place in [
            "low.rsfx:2: ",
            "main.rsfx:2: ",
            "main.rsfx:3: ",
            "main.rsfx:5: ",
        ] {
            assert!(
                text.contains(&format!("error[E0583] {place}")),
                "{command} {place}: {text}"
            );
        }
        assert!(
            text.contains("no file `low/deep.rsfx` or `low/deep/mod.rsfx`"),
            "{text}"
        );
    }
}

#[test]
fn a_head_of_many_lines_does_not_move_the_lines_behind_it() {
    let main = "#[inline]\nfn a<T>(\n    n: u64,\n    _t: T,\n) -> u64\nwhere\n    T: Copy,\n    requires n\n        > 0\n{\n    \"a\"\n}\nfn b() -> u64 { \"b\" }\nfn main() {}\n";
    let text = said("head", "check", &[("main.rsfx", main)]);
    for line in [11, 13] {
        assert!(
            text.contains(&format!("error[E0308] main.rsfx:{line}: ")),
            "{text}"
        );
    }
}

#[test]
fn many_globs_that_lead_nowhere_are_read_in_time() {
    let globs: String = (0..40)
        .map(|n| format!("use there{n}::*;\nuse crate::here{n}::*;\n"))
        .collect();
    let main = format!(
        "{globs}fn f(a: Some, b: Other) -> More {{ make(a, b) }}\nfn main() {{ println!(\"x\"); }}\n"
    );
    let text = said("globs", "check", &[("main.rsfx", &main)]);
    assert!(text.contains("error[E0101] main.rsfx:82: "), "{text}");
}

#[test]
fn a_doc_comment_does_not_move_the_lines_behind_it() {
    let main = r#"/// One.
/// Two.
/// Three.
struct Raw {
    a: Missing1,
}

/// One.
/// Two.

// between
#[linear]
struct Lin {
    a: Missing2,
}

/// One.
/// Two.
#[effect]
trait Port {
    fn f(&self) -> Missing3;
}

/// One.
/// Two.
#[inline]
fn head(
    a: Missing4,
) {
    let x: u64 = "a";
}

struct Own;
/// One.
/// Two.
impl Own {
    fn m(&self) -> Missing5 { loop {} }
}

/// One.
/// Two.
mod inner {
    //! In.
    pub fn n() -> Missing6 { loop {} }
}
fn main() {}
"#;
    let text = said("docs", "check", &[("main.rsfx", main)]);
    let missing = main
        .lines()
        .enumerate()
        .filter(|(_, line)| line.contains("Missing"));
    let mut lines: Vec<usize> = missing.map(|(at, _)| at + 1).collect();
    lines.push(
        1 + main
            .lines()
            .position(|line| line.contains("let x: u64"))
            .unwrap(),
    );
    for line in &lines {
        assert!(
            text.contains(&format!(" main.rsfx:{line}: ")),
            "{line}: {text}"
        );
    }
    assert_eq!(text.lines().count(), lines.len(), "{text}");
    let raw = "/// One.\n\nimpl std::fmt::Display for A {\n    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { println!(\"x\"); Ok(()) }\n}\nstruct A;\n\
               /// One.\n#[linear]\n#[derive(Clone)]\nstruct P;\nfn main() {}\n";
    let text = said("docs-raw", "check", &[("main.rsfx", raw)]);
    assert!(
        text.contains("error[E0101] main.rsfx:4: ") && text.contains("error[E0202] main.rsfx:8: "),
        "{text}"
    );
}

#[test]
fn a_doc_comment_of_a_member_or_a_block_does_not_move_the_lines() {
    let main = r#"struct Own;
impl Own {
    /// One.
    /// Two.
    fn signature(&self, a: Missing1) {}

    /** One.
    Two.
    */
    #[inline]
    fn body(&self) {
        //! Inside.
        let x: Missing2;
    }

    /** One.
    Two. */
    const C: Missing3 = 0;

    /** One.
    Two. */
    fn kept(&self) -> u64
        ensures result > 0
    {
        let x: u64 = "a";
        1
    }
}

/** One.
Two.
*/
struct Raw {
    a: Missing4,
}

/** One.
Two.
*/
fn free(a: Missing5) {}

/** One.
Two.
*/
#[linear]
struct Lin {
    a: Missing6,
}
fn main() {}
"#;
    let text = said("block-docs", "check", &[("main.rsfx", main)]);
    let lines: Vec<usize> = main
        .lines()
        .enumerate()
        .filter(|(_, line)| line.contains("Missing") || line.contains("let x: u64"))
        .map(|(at, _)| at + 1)
        .collect();
    for line in &lines {
        assert!(
            text.contains(&format!(" main.rsfx:{line}: ")),
            "{line}: {text}"
        );
    }
    assert_eq!(text.lines().count(), lines.len(), "{text}");
}

#[test]
fn an_attribute_behind_a_doc_comment_is_said_of_its_line() {
    let main = "struct Own;\nimpl Own {\n    #[inline]\n    /// Doc.\n    #[must_usee]\n    fn a(&self) {}\n}\n#[inline]\n/// Doc.\n#[must_usee]\nfn b() {}\nfn main() {}\n";
    let text = said("attribute-behind-doc", "check", &[("main.rsfx", main)]);
    for line in [5, 10] {
        assert!(
            text.contains(&format!("error[RUSTC] main.rsfx:{line}: ")),
            "{line}: {text}"
        );
    }
}

#[test]
fn a_doc_comment_that_cannot_be_kept_is_said_of_its_line() {
    let inherent = "struct A;\nimpl A {\n    fn a(&self) {}\n";
    let of_trait = "struct A;\ntrait T { fn a(&self) -> u8; }\nimpl T for A {\n    fn a(&self) -> u8 ensures result > 0 { 1 }\n";
    for (name, head, line) in [("inherent", inherent, 4), ("trait", of_trait, 5)] {
        for (kind, doc, why) in [
            (
                "dangling",
                "/// About nothing.",
                "this doc comment documents nothing",
            ),
            (
                "late",
                "//! Late.",
                "an inner doc comment stands before the members of its `impl`",
            ),
        ] {
            let main = format!("{head}    {doc}\n}}\nfn main() {{}}\n");
            let text = said(&format!("{name}-{kind}"), "check", &[("main.rsfx", &main)]);
            let said_of = format!("main.rsfx: line {line}: {why}");
            assert!(text.contains(&said_of), "{said_of}: {text}");
        }
    }
    let behind_attribute = "an inner doc comment cannot follow an attribute";
    for (name, head, line, why) in [
        (
            "attribute-fn",
            "#[inline]\n//! Late.\nfn a() {}\n",
            2,
            behind_attribute,
        ),
        (
            "attribute-effect",
            "#[effect]\n//! Late.\ntrait T { fn a(&self); }\n",
            2,
            behind_attribute,
        ),
        (
            "attribute-trait-impl",
            "struct A;\ntrait T { fn a(&self) -> u8; }\nimpl T for A {\n    #[inline]\n    //! Late.\n    fn a(&self) -> u8 ensures result > 0 { 1 }\n}\n",
            5,
            behind_attribute,
        ),
        (
            "outer-doc",
            "struct A;\nimpl A {\n    /// Of the member.\n    //! Late.\n    fn a(&self) {}\n}\n",
            4,
            "an inner doc comment cannot follow an outer doc comment",
        ),
    ] {
        let main = format!("{head}fn main() {{}}\n");
        let text = said(name, "check", &[("main.rsfx", &main)]);
        let said_of = format!("main.rsfx: line {line}: {why}");
        assert!(text.contains(&said_of), "{said_of}: {text}");
    }
}

#[test]
fn an_empty_line_behind_a_mark_does_not_move_the_lines() {
    let main = r#"#[effect]
trait Store {
    fn put(&mut self, n: u64);
}

#[effect]
trait Door {
    /// Opens it.
    #[transition(Closed -> Open)]

    fn open(&mut self, a: Missing1);
}

/// A store for tests.
#[mock(Store)]

struct Kept {
    a: Missing2,
}

/// A proof.
#[linear]

struct Proof {
    a: Missing3,
}

/// Its ports.
#[effect]

struct Ports<'a, S: Store + ?Sized> {
    store: &'a S,
    a: Missing4,
}
fn main() {}
"#;
    let text = said("empty-behind-mark", "check", &[("main.rsfx", main)]);
    for (at, _) in main
        .lines()
        .enumerate()
        .filter(|(_, line)| line.contains("Missing"))
    {
        let line = at + 1;
        assert!(
            text.contains(&format!(" main.rsfx:{line}: ")),
            "{line}: {text}"
        );
    }
}

#[test]
fn a_test_that_does_not_compile_is_said_of_its_line() {
    let property = "    #[property]\n    fn p(n: u64) -> bool with {} { n == n }\n";
    let main = format!("mod a {{\n{property}{property}}}\nmod b {{\n    pub fn wrong() -> u64 {{ \"x\" }}\n}}\nfn main() {{}}\n")
        .replacen("fn p(", "fn q(", 1);
    let text = said("test-line", "test", &[("main.rsfx", &main)]);
    assert!(text.contains("error[E0308] main.rsfx:8: "), "{text}");
}
