use std::path::{Path, PathBuf};
use std::time::Duration;

use anyhow::Result;

use crate::domain::cfg::CfgSet;
use crate::domain::cfg_ways::Package;
use crate::domain::layout::LineStyle;

/// Port for finding, reading and formatting `.rsfx` sources and writing generated Rust files.
pub trait SourceStore {
    fn read_source(&self, path: &Path) -> Result<String>;
    fn write_generated(&self, path: &Path, content: &str) -> Result<()>;
    /// Replaces the text of an `.rsfx` source.
    fn write_source(&self, path: &Path, content: &str) -> Result<()>;
    /// The absolute path of the directory that relative paths start from.
    fn current_dir(&self) -> Result<PathBuf>;
    fn is_file(&self, path: &Path) -> bool;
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

/// Port for delegating the layout of Rust to `rustfmt`. A `dir` is the absolute path of the
/// directory of a source, whose configuration applies.
pub trait RustFormatter {
    /// The options that also apply to the syntax of rsfx; `None` if formatting is disabled in `dir`.
    fn style(&self, dir: &Path) -> Result<Option<LineStyle>>;
    /// Formats the Rust of one source, with `\n` as the newline.
    fn format(&self, rust: &str, dir: &Path) -> Result<std::result::Result<String, NotFormatted>>;
}

/// Why the formatter did not format some Rust, such as a syntax error.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NotFormatted {
    /// The line of that Rust, if the error is about one.
    pub line: Option<usize>,
    pub message: String,
}

/// Port for delegating Layer 2 contract proofs (`requires` / `ensures`) to Verus.
pub trait VerusVerifier {
    /// Parses and type-checks a file, and also verifies it if `proves`. The errors are JSON, in the
    /// format of `rustc`.
    fn verify(&self, verus_file: &Path, proves: bool) -> Result<ExecOutput>;
}
