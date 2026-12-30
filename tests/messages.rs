//! Diagnostics of `check` for common mistakes: each is reported once, at its line, with the fix.

use std::path::Path;
use std::process::Command;

fn check_lines(name: &str, program: &str) -> Vec<String> {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("messages")
        .join(name);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("main.rsfx"), program).unwrap();
    let args = ["check", "main.rsfx", "--work-dir", "work"];
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(dir)
        .args(args)
        .output()
        .unwrap();
    let text = String::from_utf8([out.stdout, out.stderr].concat()).unwrap();
    text.lines().map(str::to_string).collect()
}

/// A counter use case. `with`, `clause`, and `body` are the parts where a test inserts mistakes.
fn counter(with: &str, clause: &str, body: &str) -> String {
    format!(
        r#"mod app {{ pub mod count {{
#[effect] pub trait Read {{ fn get(&self) -> u64; }}
#[effect] pub trait Store: Read {{ fn set(&mut self, n: u64); }}
#[effect] pub trait Clock {{ fn now(&self) -> u64; }}
type Work = {{ mut Store, Clock }};
fn keep(n: u64) with {{ mut Store }} {{ Store::set(n) }}
fn seen() -> u64 with {{ Read }} {{ Read::get() }}
pub fn count(name: &str) -> u64
{with}
{clause}
{{
    let was = seen();
    keep(was + 1);
    {body}
    keep(Clock::now());
    was
}}
}} }}
fn main() {{}}
"#
    )
}

#[test]
fn each_mistake_is_reported_once() {
    let correct = counter(
        "with Work",
        "ensures result == result, name.len() < 99,",
        "let _ = name;",
    );
    assert_eq!(check_lines("right", &correct), ["OK"]);

    let lines = check_lines("no-with", &counter("", "", ""));
    assert_eq!(lines.len(), 2, "{lines:#?}");
    assert!(
        lines[0].contains("main.rsfx:13: ") && lines[0].contains("requiring effect `Store`"),
        "{lines:#?}"
    );
    assert!(
        lines[0].ends_with("(needed on lines 12, 15, too)"),
        "{lines:#?}"
    );
    assert!(
        lines[1].contains("main.rsfx:15: ") && lines[1].contains("requiring effect `Clock`"),
        "{lines:#?}"
    );

    let lines = check_lines("not-mut", &counter("with { Store, Clock }", "", ""));
    assert_eq!(lines.len(), 1, "{lines:#?}");
    assert!(
        lines[0].contains("[E0104] main.rsfx:13: ")
            && lines[0].ends_with("(needed on line 15, too)"),
        "{lines:#?}"
    );

    let lines = check_lines("alias", &counter("with Works", "", ""));
    assert_eq!(lines.len(), 1, "{lines:#?}");
    assert!(
        lines[0].contains("names `Works` in its `with`, which is not a declared effect or alias"),
        "{lines:#?}"
    );

    let lines = check_lines(
        "contract",
        &counter("with Work", "ensures Clock::now() > 0", ""),
    );
    assert_eq!(lines.len(), 2, "{lines:#?}");
    assert!(
        lines[0].starts_with("warning[W0401] main.rsfx:10: "),
        "{lines:#?}"
    );
    assert!(
        lines[1].contains("main.rsfx:10: ") && lines[1].ends_with("may use no effect"),
        "{lines:#?}"
    );

    let lines = check_lines(
        "semicolon",
        &counter("with Work", "ensures result > 0;", ""),
    );
    assert!(
        lines.len() == 1 && lines[0].contains("line 10: a contract takes no `;`"),
        "{lines:#?}"
    );
}

#[test]
fn type_errors_are_reported_together_with_effect_errors() {
    // `loud` has an rsfx error, `count` a rustc error.
    let loud = "\nfn loud() { println!(\"x\"); let n: u64 = \"x\"; }\n";
    let lines = check_lines(
        "both",
        &(counter("with Work", "", "let n: &str = was;") + loud),
    );
    assert_eq!(lines.len(), 2, "{lines:#?}");
    assert!(lines[0].contains("[E0101] main.rsfx:21: "), "{lines:#?}");
    assert!(
        lines[1].contains("[E0308] main.rsfx:14: mismatched types: expected `&str`, found `u64`"),
        "{lines:#?}"
    );

    let lines = check_lines("value", &counter("with Work", "", "let _ = Clock.now();"));
    assert!(
        lines.len() == 1 && lines[0].contains("call `Clock::operation(..)` to use it"),
        "{lines:#?}"
    );

    // When a module file is missing, rustc errors would be noise, so only E0583 is reported.
    let lines = check_lines("missing", "mod gone;\nfn main() { gone::f(); }\n");
    assert!(lines.len() == 1 && lines[0].contains("E0583"), "{lines:#?}");
}

#[test]
fn version_flags_print_the_version() {
    for flag in ["--version", "-V"] {
        let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
            .arg(flag)
            .output()
            .unwrap();
        let stdout = String::from_utf8(out.stdout).unwrap();
        assert!(out.status.success(), "{flag}: {stdout}");
        assert_eq!(stdout, concat!("rsfx ", env!("CARGO_PKG_VERSION"), "\n"));
    }
}
