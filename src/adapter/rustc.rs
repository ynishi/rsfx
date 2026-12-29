use std::fs;
use std::path::Path;
use std::process::Command;

use anyhow::{Context, Result, bail};

use crate::app::port::{ExecOutput, RustCompiler};
use crate::domain::cfg::On;
use crate::domain::cfg_ways::Package;

/// For what is there for tests alone. Not `--test`: that would run the `#[test]` functions in place
/// of `main`.
pub const TEST: [&str; 2] = ["--cfg=test", "-Aexplicit_builtin_cfgs_in_flags"];

/// What `--print cfg` says: a predicate on each line.
pub fn read_cfg(said: &str) -> Result<On> {
    let lines = said.lines().filter(|line| !line.trim().is_empty());
    let atoms = lines.map(|line| {
        line.parse()
            .with_context(|| format!("rustc says `{line}` of its `cfg`s, which rsfx cannot read"))
    });
    atoms.collect()
}

pub struct SystemRustc;

impl RustCompiler for SystemRustc {
    fn check(&self, rust_file: &Path, work_dir: &Path, is_lib: bool) -> Result<ExecOutput> {
        fs::create_dir_all(work_dir)?;
        let mut cmd = Command::new("rustc");
        cmd.arg("--edition=2024")
            .arg("--emit=metadata")
            .arg("--error-format=json")
            .arg("--out-dir")
            .arg(work_dir);
        if is_lib {
            cmd.arg("--crate-type=lib");
        }
        let out = cmd
            .arg(rust_file)
            .output()
            .context("failed to invoke rustc")?;
        Ok(to_exec_output(out))
    }

    fn build(&self, rust_file: &Path, output_bin: &Path) -> Result<ExecOutput> {
        build_with(&[], rust_file, output_bin)
    }

    fn build_test(&self, rust_file: &Path, output_bin: &Path) -> Result<ExecOutput> {
        build_with(&TEST, rust_file, output_bin)
    }

    fn test_cfg(&self, _: &Path) -> Result<On> {
        let mut cmd = Command::new("rustc");
        let out = cmd
            .args(TEST)
            .args(["--print", "cfg"])
            .output()
            .context("failed to invoke rustc")?;
        if !out.status.success() {
            bail!("{}", String::from_utf8_lossy(&out.stderr));
        }
        read_cfg(&String::from_utf8_lossy(&out.stdout))
    }

    fn package(&self) -> Result<Package> {
        Ok(Package::default())
    }

    fn run_binary(&self, binary: &Path) -> Result<ExecOutput> {
        let out = Command::new(binary)
            .output()
            .with_context(|| format!("failed to run {}", binary.display()))?;
        Ok(to_exec_output(out))
    }
}

fn build_with(flags: &[&str], rust_file: &Path, output_bin: &Path) -> Result<ExecOutput> {
    if let Some(parent) = output_bin.parent() {
        fs::create_dir_all(parent)?;
    }
    let out = Command::new("rustc")
        .arg("--edition=2024")
        .arg("--error-format=json")
        .args(flags)
        .arg("-o")
        .arg(output_bin)
        .arg(rust_file)
        .output()
        .context("failed to invoke rustc")?;
    Ok(to_exec_output(out))
}

fn to_exec_output(out: std::process::Output) -> ExecOutput {
    ExecOutput {
        success: out.status.success(),
        stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
    }
}
