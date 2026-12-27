use std::io::ErrorKind;
use std::path::Path;
use std::process::Command;

use anyhow::{Context, Result};

use crate::app::port::{ExecOutput, VerusVerifier};

pub struct SystemVerus;

impl VerusVerifier for SystemVerus {
    fn verify(&self, verus_file: &Path, proves: bool) -> Result<ExecOutput> {
        let mut command = Command::new("verus");
        command
            .args(["--edition=2024", "--error-format=json"])
            .arg(verus_file);
        if !proves {
            command.arg("--no-verify");
        }
        match command.output() {
            Ok(out) => Ok(ExecOutput {
                success: out.status.success(),
                stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
                stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
            }),
            Err(err) if err.kind() == ErrorKind::NotFound => Ok(ExecOutput {
                success: false,
                stdout: String::new(),
                stderr: "verus binary not found in PATH (install Verus to run Layer 2 SMT proofs; use `rsfx emit-verus` to inspect generated proof obligations)".to_string(),
            }),
            Err(err) => Err(err).context("failed to invoke verus"),
        }
    }
}
