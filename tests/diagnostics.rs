//! A diagnostic names the `.rsfx` file that contains its line, whether rsfx or rustc reported it.

use std::path::Path;
use std::process::Command;

/// Runs `rsfx <command>` on a program of these files (the first is its entry), asserts that it
/// fails, and returns its output.
fn failing_output(name: &str, command: &str, files: &[(&str, &str)]) -> String {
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
fn an_rsfx_diagnostic_names_the_file() {
    let low = "\nmod inner {\n    pub fn f() { println!(\"x\"); }\n}\n#[linear]\n#[derive(Clone)]\nstruct P;\n";
    let text = failing_output("rsfx", "check", &[("main.rsfx", MAIN), ("low.rsfx", low)]);
    assert!(text.contains("error[E0101] low.rsfx:3: "), "{text}");
    assert!(text.contains("error[E0202] low.rsfx:5: "), "{text}");
}

#[test]
fn a_rustc_error_names_the_file_before_inside_and_after_a_module() {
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
        let text = failing_output(&format!("rustc-{command}"), command, &files);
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
fn a_parse_error_names_the_file() {
    let text = failing_output(
        "parse",
        "check",
        &[("main.rsfx", MAIN), ("low.rsfx", "\nfn f() { let = 1; }\n")],
    );
    assert!(text.contains("low.rsfx: line 2: "), "{text}");
}

#[test]
fn json_diagnostics_include_the_file() {
    let low = "pub fn f() { println!(\"x\"); }\n";
    failing_output("json", "check", &[("main.rsfx", MAIN), ("low.rsfx", low)]);
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(Path::new(env!("CARGO_TARGET_TMPDIR")).join("diagnostics/json"))
        .args(["--work-dir", "work", "check", "main.rsfx", "--json"])
        .output()
        .unwrap();
    let json: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(json["diagnostics"][0]["file"], "low.rsfx");
    assert_eq!(json["diagnostics"][0]["line"], 1);
}

const MISSING_EFFECT: &str = "pub fn f() { println!(\"x\"); }\n";

#[test]
fn module_files_are_resolved_as_rustc_does() {
    let main = "mod low;\nmod old;\nmod near { mod by; }\n#[path = \"else/where.rsfx\"]\nmod far;\nfn main() {}\n";
    let files = [
        ("main.rsfx", main),
        ("low.rsfx", "mod deep;\nmod here { mod below; }\n"),
        // A sibling of `low.rsfx`, so not its submodule.
        ("deep.rsfx", "this is not read"),
        ("low/deep.rsfx", MISSING_EFFECT),
        ("low/here/below.rsfx", MISSING_EFFECT),
        ("old/mod.rsfx", "mod deep;\n"),
        ("old/deep.rsfx", MISSING_EFFECT),
        ("near/by.rsfx", MISSING_EFFECT),
        ("else/where.rsfx", "mod next;\n"),
        ("else/next.rsfx", MISSING_EFFECT),
    ];
    let text = failing_output("places", "check", &files);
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
fn module_file_errors_are_reported() {
    let main = "mod low;\nmod twice;\n#[path = \"gone.rsfx\"]\nmod far;\n#[path = \"main.rsfx\"]\nmod me;\nfn main() {}\n";
    let files = [
        ("main.rsfx", main),
        ("low.rsfx", "\nmod deep;\n"),
        ("deep.rsfx", ""),
        ("twice.rsfx", ""),
        ("twice/mod.rsfx", ""),
    ];
    for command in ["check", "run", "test", "verify"] {
        let text = failing_output(&format!("missing-{command}"), command, &files);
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
fn a_multiline_fn_header_preserves_line_numbers() {
    let main = "#[inline]\nfn a<T>(\n    n: u64,\n    _t: T,\n) -> u64\nwhere\n    T: Copy,\n    requires n\n        > 0\n{\n    \"a\"\n}\nfn b() -> u64 { \"b\" }\nfn main() {}\n";
    let text = failing_output("head", "check", &[("main.rsfx", main)]);
    for line in [11, 13] {
        assert!(
            text.contains(&format!("error[E0308] main.rsfx:{line}: ")),
            "{text}"
        );
    }
}

#[test]
fn many_unresolved_globs_are_checked_in_time() {
    let globs: String = (0..40)
        .map(|n| format!("use there{n}::*;\nuse crate::here{n}::*;\n"))
        .collect();
    let main = format!(
        "{globs}fn f(a: Some, b: Other) -> More {{ make(a, b) }}\nfn main() {{ println!(\"x\"); }}\n"
    );
    let text = failing_output("globs", "check", &[("main.rsfx", &main)]);
    assert!(text.contains("error[E0101] main.rsfx:82: "), "{text}");
}

#[test]
fn doc_comments_preserve_line_numbers() {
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
    let text = failing_output("docs", "check", &[("main.rsfx", main)]);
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
    let text = failing_output("docs-raw", "check", &[("main.rsfx", raw)]);
    assert!(
        text.contains("error[E0101] main.rsfx:4: ") && text.contains("error[E0202] main.rsfx:8: "),
        "{text}"
    );
}

#[test]
fn member_and_block_doc_comments_preserve_line_numbers() {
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
    let text = failing_output("block-docs", "check", &[("main.rsfx", main)]);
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
fn an_attribute_after_a_doc_comment_is_reported_at_its_line() {
    let main = "struct Own;\nimpl Own {\n    #[inline]\n    /// Doc.\n    #[must_usee]\n    fn a(&self) {}\n}\n#[inline]\n/// Doc.\n#[must_usee]\nfn b() {}\nfn main() {}\n";
    let text = failing_output("attribute-behind-doc", "check", &[("main.rsfx", main)]);
    for line in [5, 10] {
        assert!(
            text.contains(&format!("error[RUSTC] main.rsfx:{line}: ")),
            "{line}: {text}"
        );
    }
}

#[test]
fn a_misplaced_doc_comment_is_reported_at_its_line() {
    let inherent = "struct A;\nimpl A {\n    fn a(&self) {}\n";
    let trait_impl = "struct A;\ntrait T { fn a(&self) -> u8; }\nimpl T for A {\n    fn a(&self) -> u8 ensures result > 0 { 1 }\n";
    for (name, head, line) in [("inherent", inherent, 4), ("trait", trait_impl, 5)] {
        for (kind, doc, why) in [
            (
                "dangling",
                "/// About nothing.",
                "this doc comment documents nothing",
            ),
            (
                "late",
                "//! Late.",
                "an inner doc comment must precede the members of its `impl`",
            ),
        ] {
            let main = format!("{head}    {doc}\n}}\nfn main() {{}}\n");
            let text = failing_output(&format!("{name}-{kind}"), "check", &[("main.rsfx", &main)]);
            let expected = format!("main.rsfx: line {line}: {why}");
            assert!(text.contains(&expected), "{expected}: {text}");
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
        let text = failing_output(name, "check", &[("main.rsfx", &main)]);
        let expected = format!("main.rsfx: line {line}: {why}");
        assert!(text.contains(&expected), "{expected}: {text}");
    }
}

#[test]
fn a_blank_line_after_an_attribute_preserves_line_numbers() {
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
    let text = failing_output("empty-behind-mark", "check", &[("main.rsfx", main)]);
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
fn a_compile_error_in_a_test_is_reported_at_its_line() {
    let property = "    #[property]\n    fn p(n: u64) -> bool with {} { n == n }\n";
    let main = format!("mod a {{\n{property}{property}}}\nmod b {{\n    pub fn wrong() -> u64 {{ \"x\" }}\n}}\nfn main() {{}}\n")
        .replacen("fn p(", "fn q(", 1);
    let text = failing_output("test-line", "test", &[("main.rsfx", &main)]);
    assert!(text.contains("error[E0308] main.rsfx:8: "), "{text}");
}
