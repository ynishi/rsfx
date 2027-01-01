use std::io::ErrorKind;
use std::path::Path;
use std::process::Command;
use std::time::Duration;

use anyhow::{Context, Result};

use crate::adapter::EDITION;
use crate::adapter::rustc::execute;
use crate::app::port::{ExecOutput, VerusVerifier};

pub struct SystemVerus;

impl VerusVerifier for SystemVerus {
    fn verify(&self, verus_file: &Path, proves: bool) -> Result<ExecOutput> {
        let mut command = Command::new("verus");
        command
            .arg(format!("--edition={EDITION}"))
            .arg("--error-format=json")
            .arg(verus_file);
        if !proves {
            command.arg("--no-verify");
        }
        match execute(&mut command) {
            Ok(out) => Ok(out),
            Err(err) if err.kind() == ErrorKind::NotFound => Ok(ExecOutput {
                success: false,
                stdout: String::new(),
                stderr: "verus binary not found in PATH (install Verus to run Layer 2 SMT proofs; use `rsfx emit-verus` to inspect generated proof obligations)".to_string(),
                elapsed: Duration::ZERO,
            }),
            Err(err) => Err(err).context("failed to invoke verus"),
        }
    }
}
