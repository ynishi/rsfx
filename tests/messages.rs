//! What `check` says of a mistake that is easily made: once, where it is made, and with what it
//! takes to mend it.

use std::path::Path;
use std::process::Command;

fn checked(name: &str, program: &str) -> Vec<String> {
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

/// The usecase of a counter; `with`, `clause` and `body` are what is written wrong.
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
fn one_mistake_is_said_once() {
    let right = counter(
        "with Work",
        "ensures result == result, name.len() < 99,",
        "let _ = name;",
    );
    assert_eq!(checked("right", &right), ["OK"]);

    let said = checked("no-with", &counter("", "", ""));
    assert_eq!(said.len(), 2, "{said:#?}");
    assert!(
        said[0].contains("main.rsfx:13: ") && said[0].contains("requiring effect `Store`"),
        "{said:#?}"
    );
    assert!(
        said[0].ends_with("(needed on lines 12, 15, too)"),
        "{said:#?}"
    );
    assert!(
        said[1].contains("main.rsfx:15: ") && said[1].contains("requiring effect `Clock`"),
        "{said:#?}"
    );

    let said = checked("not-mut", &counter("with { Store, Clock }", "", ""));
    assert_eq!(said.len(), 1, "{said:#?}");
    assert!(
        said[0].contains("[E0104] main.rsfx:13: ") && said[0].ends_with("(needed on line 15, too)"),
        "{said:#?}"
    );

    let said = checked("alias", &counter("with Works", "", ""));
    assert_eq!(said.len(), 1, "{said:#?}");
    assert!(
        said[0].contains("names `Works` in its `with`, which is no effect and no alias"),
        "{said:#?}"
    );

    let said = checked(
        "contract",
        &counter("with Work", "ensures Clock::now() > 0", ""),
    );
    assert_eq!(said.len(), 2, "{said:#?}");
    assert!(
        said[0].starts_with("warning[W0401] main.rsfx:10: "),
        "{said:#?}"
    );
    assert!(
        said[1].contains("main.rsfx:10: ") && said[1].ends_with("uses no effect"),
        "{said:#?}"
    );

    let said = checked(
        "semicolon",
        &counter("with Work", "ensures result > 0;", ""),
    );
    assert!(
        said.len() == 1 && said[0].contains("line 10: a contract ends without `;`"),
        "{said:#?}"
    );
}

#[test]
fn a_mistake_in_types_is_said_beside_one_in_effects() {
    // `loud` is wrong for rsfx, `count` for rustc.
    let loud = "\nfn loud() { println!(\"x\"); let n: u64 = \"x\"; }\n";
    let said = checked(
        "both",
        &(counter("with Work", "", "let n: &str = was;") + loud),
    );
    assert_eq!(said.len(), 2, "{said:#?}");
    assert!(said[0].contains("[E0101] main.rsfx:21: "), "{said:#?}");
    assert!(
        said[1].contains("[E0308] main.rsfx:14: mismatched types: expected `&str`, found `u64`"),
        "{said:#?}"
    );

    let said = checked("value", &counter("with Work", "", "let _ = Clock.now();"));
    assert!(
        said.len() == 1 && said[0].contains("`Clock::operation(..)` uses it"),
        "{said:#?}"
    );

    // Where a file is missing, what rustc would say is of no use.
    let said = checked("missing", "mod gone;\nfn main() { gone::f(); }\n");
    assert!(said.len() == 1 && said[0].contains("E0583"), "{said:#?}");
}

#[test]
fn it_says_its_version() {
    for flag in ["--version", "-V"] {
        let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
            .arg(flag)
            .output()
            .unwrap();
        let said = String::from_utf8(out.stdout).unwrap();
        assert!(out.status.success(), "{flag}: {said}");
        assert_eq!(said, concat!("rsfx ", env!("CARGO_PKG_VERSION"), "\n"));
    }
}
