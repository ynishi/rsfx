use std::process::Command;

fn rsfx_bin() -> &'static str {
    env!("CARGO_BIN_EXE_rsfx")
}

#[test]
fn checks_runs_and_tests_program_using_external_crates_via_manifest_path() {
    let dir = std::path::Path::new("target/rsfx-test-external-crates");
    std::fs::create_dir_all(dir).unwrap();

    // 1. Library check using external proc-macro (`serde::Serialize`) and `serde_json`
    let lib_file = dir.join("lib_serde.rsfx");
    std::fs::write(
        &lib_file,
        r#"
use serde::Serialize;

#[derive(Serialize)]
pub struct Payload {
    pub id: u64,
    pub label: String,
}

pub fn encode(id: u64) -> String with {} {
    let p = Payload {
        id,
        label: "ok".to_string(),
    };
    serde_json::to_string(&p).unwrap()
}
"#,
    )
    .unwrap();

    let check_out = Command::new(rsfx_bin())
        .args([
            "--work-dir",
            "target/rsfx-test-external-crates",
            "--manifest-path",
            "Cargo.toml",
            "check",
            lib_file.to_str().unwrap(),
        ])
        .output()
        .expect("run rsfx check with --manifest-path");
    assert!(
        check_out.status.success(),
        "lib check failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&check_out.stdout),
        String::from_utf8_lossy(&check_out.stderr)
    );

    // 2. Run binary + PBT using `serde_json`
    let bin_file = dir.join("bin_serde.rsfx");
    std::fs::write(
        &bin_file,
        r#"
use serde::Serialize;

#[derive(Serialize)]
struct Item {
    n: u64,
}

#[property(cases = 20, seed = 1)]
fn json_roundtrip_contains_number(n: u64) -> bool with {} {
    let s = serde_json::to_string(&Item { n }).unwrap();
    s.contains(&n.to_string())
}

fn main() with { Console } {
    let s = serde_json::to_string(&Item { n: 42 }).unwrap();
    println!("{}", s);
}
"#,
    )
    .unwrap();

    let run_out = Command::new(rsfx_bin())
        .args([
            "--work-dir",
            "target/rsfx-test-external-crates",
            "--manifest-path",
            "Cargo.toml",
            "run",
            bin_file.to_str().unwrap(),
        ])
        .output()
        .expect("run rsfx run with --manifest-path");
    assert!(
        run_out.status.success(),
        "run failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&run_out.stdout),
        String::from_utf8_lossy(&run_out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&run_out.stdout).trim(),
        "{\"n\":42}"
    );

    let test_out = Command::new(rsfx_bin())
        .args([
            "--work-dir",
            "target/rsfx-test-external-crates",
            "--manifest-path",
            "Cargo.toml",
            "test",
            bin_file.to_str().unwrap(),
        ])
        .output()
        .expect("run rsfx test with --manifest-path");
    assert!(
        test_out.status.success(),
        "pbt test failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&test_out.stdout),
        String::from_utf8_lossy(&test_out.stderr)
    );
    assert!(String::from_utf8_lossy(&test_out.stdout).contains("ALL 1 PROPERTY TEST(S) PASSED"));
}
