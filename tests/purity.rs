//! `with {}` means pure. `tests/purity/refused_*.rsfx` are ways around that, each refused with the
//! code its first line says; `accepted_*.rsfx` look alike and are fine.

use std::path::Path;
use std::process::Command;

#[test]
fn what_is_not_pure_is_said_and_what_is_pure_is_left_alone() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/purity");
    let work_dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("purity");
    let mut wrong = Vec::new();
    let mut seen = (0, 0);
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
        let said = String::from_utf8_lossy(&out.stdout);
        let first_line = source.lines().next().unwrap_or_default();
        let as_expected = match first_line.strip_prefix("// refused: ") {
            Some(code) => {
                seen.0 += 1;
                !out.status.success()
                    && said
                        .lines()
                        .any(|line| line.starts_with(&format!("error[{code}]")))
            }
            None => {
                seen.1 += 1;
                assert_eq!(first_line, "// accepted", "{}", file.display());
                out.status.success()
            }
        };
        if !as_expected {
            let errors = String::from_utf8_lossy(&out.stderr);
            wrong.push(format!("{}: {said}{errors}", file.display()));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    assert!(seen.0 > 0 && seen.1 > 0, "{seen:?}");
}
