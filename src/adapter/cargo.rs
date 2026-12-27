use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result, anyhow};

use crate::app::port::{ExecOutput, RustCompiler};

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
        is_lib: bool,
        include_dev: bool,
    ) -> Result<(PathBuf, PathBuf)> {
        let manifest_abs = fs::canonicalize(&self.manifest_path).with_context(|| {
            format!(
                "failed to resolve manifest path {}",
                self.manifest_path.display()
            )
        })?;
        let orig_dir = manifest_abs
            .parent()
            .ok_or_else(|| anyhow!("manifest path has no parent directory"))?;
        let orig_toml = fs::read_to_string(&manifest_abs)
            .with_context(|| format!("failed to read {}", manifest_abs.display()))?;

        let rust_abs = fs::canonicalize(rust_file)
            .with_context(|| format!("failed to resolve {}", rust_file.display()))?;
        let pkg_dir = work_dir.join("rsfx_cargo_pkg");
        fs::create_dir_all(&pkg_dir)?;

        let mut deps_body = extract_section(&orig_toml, "dependencies", orig_dir);
        if include_dev {
            let dev_body = extract_section(&orig_toml, "dev-dependencies", orig_dir);
            if !dev_body.is_empty() {
                if !deps_body.is_empty() {
                    deps_body.push('\n');
                }
                deps_body.push_str(&dev_body);
            }
        }

        // What a `#[cfg(feature = "..")]` asks for, with the ones that are on by default.
        let features = extract_section(&orig_toml, "features", orig_dir);

        let target_section = if is_lib {
            format!("[lib]\nname = \"rsfx_unit\"\npath = {:?}\n", rust_abs)
        } else {
            format!("[[bin]]\nname = \"rsfx_unit\"\npath = {:?}\n", rust_abs)
        };

        let generated_toml = format!(
            "[package]\nname = \"rsfx_unit\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[workspace]\n\n{target_section}\n[dependencies]\n{deps_body}\n\n[features]\n{features}\n"
        );
        let gen_manifest = pkg_dir.join("Cargo.toml");
        fs::write(&gen_manifest, generated_toml)?;

        // Reuse the project's Cargo.lock if present so dependency resolution stays offline/pinned.
        if let Some(lock_src) = find_cargo_lock(orig_dir) {
            let lock_dst = pkg_dir.join("Cargo.lock");
            if !lock_dst.exists() {
                let _ = fs::copy(lock_src, lock_dst);
            }
        }

        let target_dir = work_dir.join("cargo-target");
        Ok((gen_manifest, target_dir))
    }

    fn run_cargo(
        &self,
        subcommand: &str,
        rust_file: &Path,
        work_dir: &Path,
        is_lib: bool,
        include_dev: bool,
        extra_rustc_args: &[&str],
    ) -> Result<(bool, String, Option<PathBuf>, String)> {
        let (gen_manifest, target_dir) =
            self.prepare_package(rust_file, work_dir, is_lib, include_dev)?;
        let mut cmd = Command::new("cargo");
        cmd.arg(subcommand)
            .arg("--manifest-path")
            .arg(&gen_manifest)
            .arg("--message-format=json")
            .env("CARGO_TARGET_DIR", &target_dir);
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
                        == Some("rsfx_unit");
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
        let (success, stderr, _, _) =
            self.run_cargo("check", rust_file, work_dir, is_lib, false, &[])?;
        Ok(ExecOutput {
            success,
            stdout: String::new(),
            stderr,
        })
    }

    fn build(&self, rust_file: &Path, output_bin: &Path) -> Result<ExecOutput> {
        self.build_internal("build", rust_file, output_bin, false, &[])
    }

    fn build_test(&self, rust_file: &Path, output_bin: &Path) -> Result<ExecOutput> {
        self.build_internal(
            "rustc",
            rust_file,
            output_bin,
            true,
            &["--cfg=test", "-Aexplicit_builtin_cfgs_in_flags"],
        )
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
        include_dev: bool,
        extra_rustc_args: &[&str],
    ) -> Result<ExecOutput> {
        let work_dir = output_bin
            .parent()
            .unwrap_or_else(|| Path::new("target/rsfx-work"));
        fs::create_dir_all(work_dir)?;

        let (success, stderr, executable, raw_stderr) = self.run_cargo(
            subcommand,
            rust_file,
            work_dir,
            false,
            include_dev,
            extra_rustc_args,
        )?;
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

fn find_cargo_lock(start: &Path) -> Option<PathBuf> {
    let mut cur = Some(start);
    while let Some(dir) = cur {
        let candidate = dir.join("Cargo.lock");
        if candidate.is_file() {
            return Some(candidate);
        }
        cur = dir.parent();
    }
    None
}

/// Extract lines under `[section]` from a Cargo.toml, rewriting relative `path = "..."`
/// entries into absolute paths anchored at `orig_dir`.
fn extract_section(toml: &str, section: &str, orig_dir: &Path) -> String {
    let target_header = format!("[{section}]");
    let mut in_section = false;
    let mut lines = Vec::new();

    for line in toml.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with('[') && !trimmed.starts_with("[[") {
            in_section = trimmed == target_header;
            continue;
        }
        if trimmed.starts_with("[[") {
            in_section = false;
            continue;
        }
        if in_section {
            lines.push(rewrite_relative_path(line, orig_dir));
        }
    }

    lines.join("\n")
}

fn rewrite_relative_path(line: &str, orig_dir: &Path) -> String {
    let Some(idx) = line.find("path") else {
        return line.to_string();
    };
    let after_key = &line[idx + 4..];
    let Some(eq_off) = after_key.find('=') else {
        return line.to_string();
    };
    let after_eq = &after_key[eq_off + 1..];
    let Some(q1) = after_eq.find('"') else {
        return line.to_string();
    };
    let after_q1 = &after_eq[q1 + 1..];
    let Some(q2) = after_q1.find('"') else {
        return line.to_string();
    };
    let raw_path = &after_q1[..q2];
    let p = Path::new(raw_path);
    if p.is_absolute() {
        return line.to_string();
    }
    let resolved = orig_dir.join(p);
    let abs = fs::canonicalize(&resolved).unwrap_or(resolved);
    let prefix_end = idx + 4 + eq_off + 1 + q1;
    let suffix_start = prefix_end + 1 + q2 + 1;
    format!("{}{:?}{}", &line[..prefix_end], abs, &line[suffix_start..])
}
