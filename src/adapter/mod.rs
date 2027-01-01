pub mod cargo;
mod cargo_manifest;
pub mod cli_view;
pub mod fs_store;
pub mod rustc;
pub mod rustfmt;
pub mod verus;

/// The edition of the Rust that rsfx generates, and of the Rust in its sources.
const EDITION: &str = "2024";
