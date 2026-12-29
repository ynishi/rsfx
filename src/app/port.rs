use std::path::Path;

use anyhow::Result;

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
}

/// Port for delegating ownership/type checking, native codegen, and execution to `rustc`.
pub trait RustCompiler {
    fn check(&self, rust_file: &Path, work_dir: &Path, is_lib: bool) -> Result<ExecOutput>;
    fn build(&self, rust_file: &Path, output_bin: &Path) -> Result<ExecOutput>;
    /// The same as `build`, with what stands under `#[cfg(test)]`.
    fn build_test(&self, rust_file: &Path, output_bin: &Path) -> Result<ExecOutput>;
    /// The `cfg`s that hold where `build_test` compiles, a line for each (`feature = "a"`).
    fn test_cfg(&self, work_dir: &Path) -> Result<String>;
    /// What is known of the package that the program is of.
    fn package(&self) -> Result<Package>;
    fn run_binary(&self, binary: &Path) -> Result<ExecOutput>;
}

/// Port for delegating Layer 2 contract proofs (`requires` / `ensures`) to Verus.
pub trait VerusVerifier {
    /// Read a file, and prove what it says if `proves`. The errors are JSON, as `rustc` writes them.
    fn verify(&self, verus_file: &Path, proves: bool) -> Result<ExecOutput>;
}
