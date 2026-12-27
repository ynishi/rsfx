//! Pure Rust-based language with typed effects, linear resources, and verifiable contracts.
//!
//! `rsfx` compiles `.rsfx` sources by verifying typed effect signatures, linear resource
//! ownership, module boundary contracts, and algebraic properties, then lowering them to
//! standard Rust (or Verus proof targets) for compilation and execution.
//!
//! # Commands
//!
//! - `rsfx check <file>` — parse and verify effects, linear types, and module contracts.
//! - `rsfx build <file>` — verify, lower to Rust, and compile via `rustc` or Cargo.
//! - `rsfx run <file>` — build and execute the resulting binary.
//! - `rsfx test <file>` — run deterministic property-based tests (`#[property]`) and contract checks.
//! - `rsfx emit-rust <file>` — emit the lowered Rust source without invoking `rustc`.
//! - `rsfx emit-verus <file>` — emit a Verus-compatible proof target for `#[verify]` items.
//!
//! # Output
//!
//! - Diagnostics, verification summaries, and compiler errors are written to `stderr`.
//! - Emitted source (`emit-rust`, `emit-verus`) and program output (`run`) are written to `stdout`.
//!
//! # Exit codes
//!
//! - `0` — all checks, builds, tests, or emissions succeeded.
//! - `1` — a parse error, effect/linearity/contract violation, test failure, or I/O error occurred.

fn main() {}
