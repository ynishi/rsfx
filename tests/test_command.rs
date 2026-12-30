//! `rsfx test` on a crate: with its manifest, for one function at a time, and without the code
//! that exists only for `cargo test`.

use std::path::{Path, PathBuf};
use std::process::Command;

fn write(name: &str, files: &[(&str, &str)]) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("test-command")
        .join(name);
    std::fs::create_dir_all(&dir).unwrap();
    for (file, text) in files {
        std::fs::write(dir.join(file), text).unwrap();
    }
    dir
}

fn rsfx(dir: &Path, args: &[&str]) -> (bool, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(dir)
        .args(args)
        .output()
        .unwrap();
    (
        out.status.success(),
        String::from_utf8([out.stdout, out.stderr].concat()).unwrap(),
    )
}

const PROGRAM: &str = r#"
mod page {
    pub struct Page(u64);
    impl Page {
        pub fn new(n: u64) -> Self ensures result.0 == n { Self(n) }
        pub fn half(&self) -> u64 ensures result <= self.0 { self.0 / 2 }
    }
    pub fn broken(n: u64) -> u64 ensures result > n { n }
}
"#;

#[test]
fn only_option_selects_properties() {
    let dir = write("only", &[("main.rsfx", PROGRAM)]);
    let (ok, text) = rsfx(
        &dir,
        &[
            "test",
            "main.rsfx",
            "--work-dir",
            "work",
            "--only",
            "Page::half",
        ],
    );
    assert_eq!(
        (ok, text.as_str()),
        (
            true,
            "PASS page::Page::half (1000 cases, base_seed=1)\nALL 1 PROPERTY TEST(S) PASSED\n"
        )
    );
    let (ok, text) = rsfx(&dir, &["test", "main.rsfx", "--work-dir", "work"]);
    assert!(
        !ok && text.contains("FAILED page::broken") && text.contains("PASS page::Page::new"),
        "{text}"
    );
    // A name that matches nothing is an error, not a success.
    let (ok, text) = rsfx(
        &dir,
        &["test", "main.rsfx", "--work-dir", "work", "--only", "Pgae"],
    );
    assert!(
        !ok && text.contains("no property to test has `Pgae` in its name"),
        "{text}"
    );
}

#[test]
fn test_code_is_ignored_by_rsfx_test() {
    let tests = r#"
fn kept(n: u64) -> u64 ensures result == n { n }
#[cfg(test)]
use crate_for_tests::Thing;
#[test]
fn reads() { std::fs::read_to_string("x").unwrap(); }
#[cfg(all(test, unix))]
mod tests {
    #[test]
    fn source() { assert!(include_str!("not-there.rs").len() > std::fs::read("x").unwrap().len()); }
}
"#;
    let dir = write("tests", &[("main.rsfx", tests)]);
    let (ok, text) = rsfx(&dir, &["test", "main.rsfx", "--work-dir", "work"]);
    assert!(
        ok && text.contains("ALL 1 PROPERTY TEST(S) PASSED"),
        "{text}"
    );
    // `check` still checks the test code.
    let (ok, text) = rsfx(&dir, &["check", "main.rsfx", "--work-dir", "work"]);
    assert!(!ok && text.contains("error[E0101] main.rsfx:6: "), "{text}");
    // If the program itself has an undeclared effect, nothing runs.
    let loud = "fn loud(n: u64) -> u64 ensures result == n { std::fs::write(\"must-not-be-there\", \"x\").unwrap(); n }\n";
    let dir = write("loud", &[("main.rsfx", loud)]);
    let (ok, text) = rsfx(&dir, &["test", "main.rsfx", "--work-dir", "work"]);
    assert!(
        !ok && text.contains("error[E0101] main.rsfx:1: ")
            && !dir.join("must-not-be-there").exists(),
        "{text}"
    );
}

#[test]
fn manifest_features_apply() {
    let manifest = "[package]\nname = \"own\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[features]\ndefault = [\"wide\"]\nwide = []\nother = []\n";
    let program = r#"
#[cfg(feature = "wide")]
const MOST: u64 = 100;
#[cfg(not(feature = "wide"))]
const MOST: u64 = 1;
fn cut(n: u64) -> u64 ensures result <= 100 && (n < 100 || result == 100) { n.min(MOST) }
#[cfg(feature = "other")]
fn other(n: u64) -> u64 ensures result > n { n }
"#;
    let dir = write(
        "features",
        &[("Cargo.toml", manifest), ("main.rsfx", program)],
    );
    let (ok, text) = rsfx(
        &dir,
        &[
            "test",
            "main.rsfx",
            "--work-dir",
            "work",
            "--manifest-path",
            "Cargo.toml",
        ],
    );
    assert!(
        ok && text.contains("PASS cut (1000 cases")
            && text.contains("SKIPPED other: it is excluded by `#[cfg]`"),
        "{text}"
    );
}

#[test]
fn cfg_selects_the_items_for_the_host() {
    let program_with = |uses: [&str; 2]| {
        format!(
            "mod small {{ pub struct T {{ pub n: u8 }} }}\nmod big {{ pub struct U {{ pub name: String }} }}\n{}\n#[property]\nfn holds(t: T) -> bool {{ let _ = t; true }}\n",
            uses.join("\n")
        )
    };
    let (small, big) = (
        "#[cfg(any(unix, windows))]\nuse small::T;",
        "#[cfg(not(any(windows, unix)))]\nuse big::U as T;",
    );
    let texts = [program_with([small, big]), program_with([big, small])];
    let files = [("first.rsfx", &*texts[0]), ("last.rsfx", &*texts[1])];
    let dir = write("chosen", &files);
    for (file, _) in files {
        let (ok, text) = rsfx(&dir, &["test", file, "--work-dir", "work"]);
        assert!(ok && text.contains("PASS holds (1000 cases"), "{text}");
    }
}
