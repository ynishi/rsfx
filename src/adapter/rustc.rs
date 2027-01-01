use std::fs;
use std::path::Path;
use std::process::Command;
use std::time::Instant;

use anyhow::{Context, Result, bail};

use crate::adapter::EDITION;
use crate::app::port::{ExecOutput, RustCompiler};
use crate::domain::cfg::CfgSet;
use crate::domain::cfg_ways::Package;

/// The flags that compile the `#[cfg(test)]` code. Not `--test`: that would run the `#[test]`
/// functions instead of `main`.
pub const TEST: [&str; 2] = ["--cfg=test", "-Aexplicit_builtin_cfgs_in_flags"];

/// Parses the output of `--print cfg`: one predicate per line.
pub fn read_cfg(output: &str) -> Result<CfgSet> {
    let lines = output.lines().filter(|line| !line.trim().is_empty());
    let atoms = lines.map(|line| {
        line.parse().with_context(|| {
            format!("cannot parse `{line}` from the output of `rustc --print cfg`")
        })
    });
    atoms.collect()
}

pub struct SystemRustc;

impl RustCompiler for SystemRustc {
    fn check(&self, rust_file: &Path, work_dir: &Path, is_lib: bool) -> Result<ExecOutput> {
        fs::create_dir_all(work_dir)?;
        let mut cmd = Command::new("rustc");
        cmd.arg(format!("--edition={EDITION}"))
            .arg("--emit=metadata")
            .arg("--error-format=json")
            .arg("--out-dir")
            .arg(work_dir);
        if is_lib {
            cmd.arg("--crate-type=lib");
        }
        execute(cmd.arg(rust_file)).context("failed to invoke rustc")
    }

    fn build(&self, rust_file: &Path, output_bin: &Path) -> Result<ExecOutput> {
        build_with(&[], rust_file, output_bin)
    }

    fn build_test(&self, rust_file: &Path, output_bin: &Path) -> Result<ExecOutput> {
        build_with(&TEST, rust_file, output_bin)
    }

    fn test_cfg(&self, _: &Path) -> Result<CfgSet> {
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
        execute(&mut Command::new(binary))
            .with_context(|| format!("failed to run {}", binary.display()))
    }
}

fn build_with(flags: &[&str], rust_file: &Path, output_bin: &Path) -> Result<ExecOutput> {
    if let Some(parent) = output_bin.parent() {
        fs::create_dir_all(parent)?;
    }
    let mut cmd = Command::new("rustc");
    cmd.arg(format!("--edition={EDITION}"))
        .arg("--error-format=json")
        .args(flags)
        .arg("-o")
        .arg(output_bin)
        .arg(rust_file);
    execute(&mut cmd).context("failed to invoke rustc")
}

/// Runs a command to its end.
pub fn execute(command: &mut Command) -> std::io::Result<ExecOutput> {
    let started = Instant::now();
    let out = command.output()?;
    Ok(ExecOutput {
        success: out.status.success(),
        stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
        elapsed: started.elapsed(),
    })
}
