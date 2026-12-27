use std::path::Path;

use anyhow::Result;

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
    fn run_binary(&self, binary: &Path) -> Result<ExecOutput>;
}

/// Port for delegating Layer 2 contract proofs (`requires` / `ensures`) to Verus.
pub trait VerusVerifier {
    /// Read a file, and prove what it says if `proves`. The errors are JSON, as `rustc` writes them.
    fn verify(&self, verus_file: &Path, proves: bool) -> Result<ExecOutput>;
}
