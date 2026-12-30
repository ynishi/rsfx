//! `with {}` means pure. Each `tests/purity/refused_*.rsfx` tries to bypass this and is rejected
//! with the code on its first line; `accepted_*.rsfx` look similar and are accepted.

use std::path::Path;
use std::process::Command;

#[test]
fn rejects_impure_programs_and_accepts_pure_ones() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/purity");
    let work_dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("purity");
    let mut failures = Vec::new();
    let mut counts = (0, 0);
    for entry in std::fs::read_dir(dir).unwrap() {
        let file = entry.unwrap().path();
        let source = std::fs::read_to_string(&file).unwrap();
        let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
            .arg("--work-dir")
            .arg(&work_dir)
            .arg("check")
            .arg(&file)
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&out.stdout);
        let first_line = source.lines().next().unwrap_or_default();
        let as_expected = match first_line.strip_prefix("// refused: ") {
            Some(code) => {
                counts.0 += 1;
                !out.status.success()
                    && stdout
                        .lines()
                        .any(|line| line.starts_with(&format!("error[{code}]")))
            }
            None => {
                counts.1 += 1;
                assert_eq!(first_line, "// accepted", "{}", file.display());
                out.status.success()
            }
        };
        if !as_expected {
            let errors = String::from_utf8_lossy(&out.stderr);
            failures.push(format!("{}: {stdout}{errors}", file.display()));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    assert!(counts.0 > 0 && counts.1 > 0, "{counts:?}");
}

/// The exit code of `rsfx check` of a source, and what it says.
fn check(name: &str, source: &str) -> (Option<i32>, String) {
    let work_dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::create_dir_all(&work_dir).unwrap();
    let file = work_dir.join(format!("{name}.rsfx"));
    std::fs::write(&file, source).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .arg("--work-dir")
        .arg(&work_dir)
        .arg("check")
        .arg(&file)
        .output()
        .unwrap();
    let said = String::from_utf8_lossy(&out.stdout).into_owned();
    (out.status.code(), said)
}

#[test]
fn the_type_of_a_call_is_that_of_the_function_the_body_declares() {
    // `m::open` itself declares no effect, and is reported for that.
    let (_, said) = check(
        "local_return_type",
        r#"mod m { pub fn open() -> std::process::Command { std::process::Command::new("ls") } }
use m::open;
struct Fake;
impl Fake { fn status(&mut self) -> u32 { 1 } }
fn f() -> u32 with {} { fn open() -> Fake { Fake } open().status() }
fn main() {}
"#,
    );
    assert!(!said.contains("function `f`"), "{said}");
}

#[test]
fn uses_that_name_one_another_do_not_keep_the_check_from_ending() {
    // `rustc` rejects it; the check must get that far.
    let (code, said) = check(
        "uses_in_a_circle",
        "fn f() with {} { use b::x as a; use a::y as b; a(); }\nfn main() {}\n",
    );
    assert_eq!(code, Some(1), "{said}");
}
