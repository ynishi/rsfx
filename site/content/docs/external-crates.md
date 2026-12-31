---
title: External Crates
weight: 9
---

When an `.rsfx` program depends on crates from `Cargo.toml`, pass `--manifest-path` to delegate compilation and test linking to `cargo`:

```sh
rsfx --manifest-path path/to/Cargo.toml check path/to/main.rsfx
rsfx --manifest-path path/to/Cargo.toml run path/to/main.rsfx
rsfx --manifest-path path/to/Cargo.toml test path/to/lib.rsfx
rsfx --manifest-path path/to/Cargo.toml mutate path/to/lib.rsfx
```

## What `--manifest-path` does

1. Reads `[dependencies]` and manifest features from the target `Cargo.toml`, and for `rsfx test` and `rsfx mutate` its `[dev-dependencies]`. Entries inherited with `workspace = true` are read from `[workspace.dependencies]` of its workspace.
2. Verifies Layer 1 effects, linear resources, and module contracts on the `.rsfx` sources.
3. Lowers the program to Rust and invokes `cargo` in the configured `--work-dir` so external crates are resolved and linked cleanly.
4. Reverse-maps `rustc` JSON diagnostics back to the original `.rsfx` file and line numbers.

## Filtering tests on existing crates

When running `rsfx test` against a crate with many modules or properties, use `--only <substring>` to run only the matching properties:

```sh
rsfx --manifest-path path/to/Cargo.toml test path/to/lib.rsfx --only my_property
```
