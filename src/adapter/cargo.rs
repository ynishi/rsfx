use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result, anyhow, bail};

use crate::adapter::cargo_manifest::{self, UNIT, Unit, UnitManifest};
use crate::adapter::rustc::{TEST, read_cfg};
use crate::app::port::{ExecOutput, RustCompiler};
use crate::domain::cfg::CfgSet;
use crate::domain::cfg_ways::Package;

/// `RustCompiler` adapter that delegates compilation to `cargo` using dependencies
/// extracted from an existing `Cargo.toml` manifest (`--manifest-path`).
pub struct CargoRustc {
    manifest_path: PathBuf,
}

impl CargoRustc {
    pub fn new(manifest_path: PathBuf) -> Self {
        Self { manifest_path }
    }

    fn prepare_package(
        &self,
        rust_file: &Path,
        work_dir: &Path,
        unit: Unit,
    ) -> Result<(PathBuf, PathBuf)> {
        let manifest_abs = fs::canonicalize(&self.manifest_path).with_context(|| {
            format!(
                "failed to resolve manifest path {}",
                self.manifest_path.display()
            )
        })?;
        let rust_abs = fs::canonicalize(rust_file)
            .with_context(|| format!("failed to resolve {}", rust_file.display()))?;
        let pkg_dir = work_dir.join("rsfx_cargo_pkg");
        fs::create_dir_all(&pkg_dir)?;

        let unit_manifest = UnitManifest::new(&manifest_abs, &rust_abs, unit)?;
        let gen_manifest = pkg_dir.join("Cargo.toml");
        fs::write(&gen_manifest, unit_manifest.text)?;

        // Reuse the project's Cargo.lock if present so dependency resolution stays offline/pinned.
        let lock_dst = pkg_dir.join("Cargo.lock");
        if unit_manifest.lock_file.is_file() && !lock_dst.exists() {
            fs::copy(&unit_manifest.lock_file, &lock_dst)
                .with_context(|| format!("failed to copy {}", unit_manifest.lock_file.display()))?;
        }

        let target_dir = work_dir.join("cargo-target");
        Ok((gen_manifest, target_dir))
    }

    fn run_cargo(
        &self,
        subcommand: &str,
        rust_file: &Path,
        work_dir: &Path,
        unit: Unit,
        extra_rustc_args: &[&str],
    ) -> Result<(bool, String, Option<PathBuf>, String)> {
        let (gen_manifest, target_dir) = self.prepare_package(rust_file, work_dir, unit)?;
        let mut cmd = Command::new("cargo");
        cmd.arg(subcommand)
            .arg("--manifest-path")
            .arg(&gen_manifest)
            .arg("--message-format=json")
            .env("CARGO_TARGET_DIR", &target_dir);
        if unit == Unit::Test {
            cmd.args(["--example", UNIT]);
        }
        if !extra_rustc_args.is_empty() {
            cmd.arg("--").args(extra_rustc_args);
        }

        let out = cmd.output().context("failed to invoke cargo")?;
        let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
        let raw_stderr = String::from_utf8_lossy(&out.stderr).into_owned();

        // Extract `rustc` diagnostic JSON lines and compiled executable path from cargo JSON.
        let mut rustc_json_lines = Vec::new();
        let mut executable: Option<PathBuf> = None;

        for line in stdout.lines() {
            let Ok(val) = serde_json::from_str::<serde_json::Value>(line) else {
                continue;
            };
            match val.get("reason").and_then(|r| r.as_str()) {
                Some("compiler-message") => {
                    if let Some(msg) = val.get("message") {
                        rustc_json_lines.push(msg.to_string());
                    }
                }
                Some("compiler-artifact") => {
                    let is_unit = val
                        .get("target")
                        .and_then(|t| t.get("name"))
                        .and_then(|n| n.as_str())
                        == Some(UNIT);
                    if is_unit && let Some(exe) = val.get("executable").and_then(|e| e.as_str()) {
                        executable = Some(PathBuf::from(exe));
                    }
                }
                _ => {}
            }
        }

        let diagnostics_json = if rustc_json_lines.is_empty() {
            raw_stderr.clone()
        } else {
            rustc_json_lines.join("\n")
        };

        Ok((
            out.status.success(),
            diagnostics_json,
            executable,
            raw_stderr,
        ))
    }
}

impl RustCompiler for CargoRustc {
    fn check(&self, rust_file: &Path, work_dir: &Path, is_lib: bool) -> Result<ExecOutput> {
        let unit = if is_lib { Unit::Lib } else { Unit::Bin };
        let (success, stderr, _, _) = self.run_cargo("check", rust_file, work_dir, unit, &[])?;
        Ok(ExecOutput {
            success,
            stdout: String::new(),
            stderr,
        })
    }

    fn build(&self, rust_file: &Path, output_bin: &Path) -> Result<ExecOutput> {
        self.build_internal("build", rust_file, output_bin, Unit::Bin, &[])
    }

    fn build_test(&self, rust_file: &Path, output_bin: &Path) -> Result<ExecOutput> {
        self.build_internal("rustc", rust_file, output_bin, Unit::Test, &TEST)
    }

    fn test_cfg(&self, work_dir: &Path) -> Result<CfgSet> {
        let rust_file = work_dir.join("rsfx_cfg.rs");
        fs::create_dir_all(work_dir)?;
        fs::write(&rust_file, "fn main() {}\n")
            .with_context(|| format!("failed to write {}", rust_file.display()))?;
        let (gen_manifest, target_dir) = self.prepare_package(&rust_file, work_dir, Unit::Test)?;
        // Ask through `cargo`, so that the flags from its configuration count, too.
        let out = Command::new("cargo")
            .args(["rustc", "--example", UNIT, "--manifest-path"])
            .arg(&gen_manifest)
            .env("CARGO_TARGET_DIR", &target_dir)
            .arg("--")
            .args(TEST)
            .args(["--print", "cfg"])
            .output()
            .context("failed to invoke cargo")?;
        if !out.status.success() {
            bail!("{}", String::from_utf8_lossy(&out.stderr));
        }
        read_cfg(&String::from_utf8_lossy(&out.stdout))
    }

    fn package(&self) -> Result<Package> {
        cargo_manifest::package(&self.manifest_path)
    }

    fn run_binary(&self, binary: &Path) -> Result<ExecOutput> {
        let out = Command::new(binary)
            .output()
            .with_context(|| format!("failed to run {}", binary.display()))?;
        Ok(ExecOutput {
            success: out.status.success(),
            stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
            stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
        })
    }
}

impl CargoRustc {
    fn build_internal(
        &self,
        subcommand: &str,
        rust_file: &Path,
        output_bin: &Path,
        unit: Unit,
        extra_rustc_args: &[&str],
    ) -> Result<ExecOutput> {
        let work_dir = output_bin
            .parent()
            .unwrap_or_else(|| Path::new("target/rsfx-work"));
        fs::create_dir_all(work_dir)?;

        let (success, stderr, executable, raw_stderr) =
            self.run_cargo(subcommand, rust_file, work_dir, unit, extra_rustc_args)?;
        if !success {
            return Ok(ExecOutput {
                success: false,
                stdout: String::new(),
                stderr,
            });
        }
        let exe = executable.ok_or_else(|| {
            anyhow!("cargo build succeeded without producing an executable:\n{raw_stderr}")
        })?;
        fs::copy(&exe, output_bin).with_context(|| {
            format!(
                "failed to copy built binary {} to {}",
                exe.display(),
                output_bin.display()
            )
        })?;
        Ok(ExecOutput {
            success: true,
            stdout: String::new(),
            stderr: String::new(),
        })
    }
}
