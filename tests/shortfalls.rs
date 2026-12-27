use std::process::Command;

fn rsfx_bin() -> &'static str {
    env!("CARGO_BIN_EXE_rsfx")
}

#[test]
fn checks_library_without_main() {
    let dir = std::path::Path::new("target/rsfx-test-shortfalls-lib");
    std::fs::create_dir_all(dir).unwrap();
    let file = dir.join("lib.rsfx");
    std::fs::write(
        &file,
        r#"
pub fn add(a: u64, b: u64) -> u64 with {} {
    a + b
}
"#,
    )
    .unwrap();

    let out = Command::new(rsfx_bin())
        .args([
            "--work-dir",
            "target/rsfx-test-shortfalls-lib",
            "check",
            file.to_str().unwrap(),
        ])
        .output()
        .expect("run rsfx check on lib");

    assert!(
        out.status.success(),
        "expected lib check to pass, got:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn emit_rust_exits_nonzero_on_violation_unless_forced() {
    let dir = std::path::Path::new("target/rsfx-test-shortfalls-emit");
    std::fs::create_dir_all(dir).unwrap();
    let file = dir.join("bad.rsfx");
    std::fs::write(
        &file,
        r#"
fn pure_bad() with {} {
    println!("nope");
}
"#,
    )
    .unwrap();

    let strict = Command::new(rsfx_bin())
        .args(["emit-rust", file.to_str().unwrap()])
        .output()
        .expect("run rsfx emit-rust");
    assert!(!strict.status.success(), "emit-rust must fail on violation");
    assert!(
        strict.stdout.is_empty(),
        "emit-rust must not emit code on violation without --force"
    );

    let forced = Command::new(rsfx_bin())
        .args(["emit-rust", "--force", file.to_str().unwrap()])
        .output()
        .expect("run rsfx emit-rust --force");
    assert!(
        forced.status.success(),
        "--force should allow emitting code"
    );
    let code = String::from_utf8_lossy(&forced.stdout);
    assert!(code.contains("clippy::borrow_deref_ref"));
}

#[test]
fn test_compile_failure_is_human_readable_not_raw_rustc_json() {
    let dir = std::path::Path::new("target/rsfx-test-shortfalls-pbt-err");
    std::fs::create_dir_all(dir).unwrap();
    let file = dir.join("bad_pbt.rsfx");
    std::fs::write(
        &file,
        r#"
#[property(cases = 10, seed = 1)]
fn broken(x: u64) -> u64 with {} {
    "not a u64"
}
"#,
    )
    .unwrap();

    let out = Command::new(rsfx_bin())
        .args([
            "--work-dir",
            "target/rsfx-test-shortfalls-pbt-err",
            "test",
            file.to_str().unwrap(),
        ])
        .output()
        .expect("run rsfx test on type-error property");

    assert!(!out.status.success());
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        !stdout.contains("\"$message_type\""),
        "raw rustc JSON leaked into output:\n{stdout}"
    );
    assert!(
        stdout.contains("error[E0308]"),
        "expected formatted E0308 diagnostic, got:\n{stdout}"
    );
}

#[test]
fn emit_rust_preserves_inner_and_outer_doc_comments() {
    let dir = std::path::Path::new("target/rsfx-test-shortfalls-docs");
    std::fs::create_dir_all(dir).unwrap();
    let file = dir.join("documented.rsfx");
    std::fs::write(
        &file,
        r#"//! Crate-level documentation.

/// A documented tag struct.
pub struct Tag(pub String);

/// A documented enum.
pub enum Mode {
    Fast,
}

/// A documented constant.
pub const LIMIT: usize = 10;

/// A documented effect trait.
#[effect]
pub trait Clock {
    fn now(&self) -> u64;
}

/// A documented linear token.
#[linear]
pub struct Token(pub u64);

/// A documented effect trait with default method.
#[effect]
pub trait Store {
    fn put(&mut self, value: u64) -> usize;
    fn put_now(&mut self) -> usize with { Clock } {
        let at = Clock::now();
        self.put(at)
    }
}

/// A documented function.
pub fn greet(tag: &Tag) -> usize with {} {
    tag.0.len()
}

/// A documented inline module.
pub mod inner {
    //! Inner module documentation.

    /// A documented helper.
    pub fn helper() -> u64 with {} {
        1
    }
}
"#,
    )
    .unwrap();

    let out = Command::new(rsfx_bin())
        .args(["emit-rust", file.to_str().unwrap()])
        .output()
        .expect("run rsfx emit-rust");

    assert!(
        out.status.success(),
        "stderr:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let code = String::from_utf8_lossy(&out.stdout);
    for expected in [
        "//! Crate-level documentation.",
        "/// A documented tag struct.",
        "/// A documented enum.",
        "/// A documented constant.",
        "/// A documented effect trait.",
        "/// A documented function.",
        "/// A documented inline module.",
        "//! Inner module documentation.",
        "/// A documented helper.",
    ] {
        assert!(
            code.contains(expected),
            "missing doc comment `{expected}` in:\n{code}"
        );
    }
    assert!(
        code.contains("/// A documented effect trait.\npub trait Clock"),
        "unexpected blank line after doc comment on #[effect] trait:\n{code}"
    );
    assert!(
        code.contains("/// A documented linear token.\npub struct Token"),
        "unexpected blank line after doc comment on #[linear] struct:\n{code}"
    );
    assert!(
        code.contains("/// A documented effect trait with default method.\npub trait Store"),
        "unexpected blank line after doc comment on #[effect] trait with default method:\n{code}"
    );
    assert!(
        code.contains("__eff_Clock.now()"),
        "default method body inside documented #[effect] trait was not lowered:\n{code}"
    );
}

#[test]
fn pbt_generates_and_shrinks_vec_string_and_tuples() {
    let dir = std::path::Path::new("target/rsfx-test-shortfalls-pbt-vec");
    std::fs::create_dir_all(dir).unwrap();
    let ok_file = dir.join("containers_ok.rsfx");
    std::fs::write(
        &ok_file,
        r#"
#[property(cases = 40, seed = 3)]
fn rev_twice_is_identity(xs: Vec<u64>, pair: (String, bool)) -> bool with {} {
    let mut rev = xs.clone();
    rev.reverse();
    rev.reverse();
    let _ = pair.0.len() + (pair.1 as usize);
    rev == xs
}
"#,
    )
    .unwrap();

    let ok_out = Command::new(rsfx_bin())
        .args([
            "--work-dir",
            "target/rsfx-test-shortfalls-pbt-vec",
            "test",
            ok_file.to_str().unwrap(),
        ])
        .output()
        .expect("run rsfx test on Vec/String/tuple property");
    assert!(
        ok_out.status.success(),
        "stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&ok_out.stdout),
        String::from_utf8_lossy(&ok_out.stderr)
    );

    let fail_file = dir.join("vec_shrink.rsfx");
    std::fs::write(
        &fail_file,
        r#"
#[property(cases = 80, seed = 5)]
fn fails_when_contains_big(xs: Vec<u64>) -> bool with {} {
    !xs.iter().any(|&v| v >= 10)
}
"#,
    )
    .unwrap();

    let fail_out = Command::new(rsfx_bin())
        .args([
            "--work-dir",
            "target/rsfx-test-shortfalls-pbt-vec",
            "test",
            fail_file.to_str().unwrap(),
        ])
        .output()
        .expect("run rsfx test on failing Vec property");
    assert!(!fail_out.status.success());
    let combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&fail_out.stdout),
        String::from_utf8_lossy(&fail_out.stderr)
    );
    assert!(
        combined.contains("xs=[10]"),
        "expected Vec<u64> to shrink to [10], got:\n{combined}"
    );
}
