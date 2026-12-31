use std::path::Path;
use std::time::Duration;

use anyhow::Result;

use crate::domain::cfg::CfgSet;
use crate::domain::cfg_ways::Package;

/// Port for reading `.rsfx` sources and writing generated Rust files.
pub trait SourceStore {
    fn read_source(&self, path: &Path) -> Result<String>;
    fn write_generated(&self, path: &Path, content: &str) -> Result<()>;
}

/// Output from invoking `rustc` or executing a compiled binary.
#[derive(Debug, Clone)]
pub struct ExecOutput {
    pub success: bool,
    pub stdout: String,
    pub stderr: String,
    /// How long it ran.
    pub elapsed: Duration,
}

/// Port for delegating ownership/type checking, native codegen, and execution to `rustc`.
pub trait RustCompiler {
    fn check(&self, rust_file: &Path, work_dir: &Path, is_lib: bool) -> Result<ExecOutput>;
    fn build(&self, rust_file: &Path, output_bin: &Path) -> Result<ExecOutput>;
    /// Like `build`, but includes the `#[cfg(test)]` code.
    fn build_test(&self, rust_file: &Path, output_bin: &Path) -> Result<ExecOutput>;
    /// The `cfg` predicates that are set when `build_test` compiles.
    fn test_cfg(&self, work_dir: &Path) -> Result<CfgSet>;
    /// The information about the package of the program.
    fn package(&self) -> Result<Package>;
    fn run_binary(&self, binary: &Path) -> Result<ExecOutput>;
}

/// Port for delegating Layer 2 contract proofs (`requires` / `ensures`) to Verus.
pub trait VerusVerifier {
    /// Parses and type-checks a file, and also verifies it if `proves`. The errors are JSON, in the
    /// format of `rustc`.
    fn verify(&self, verus_file: &Path, proves: bool) -> Result<ExecOutput>;
}
