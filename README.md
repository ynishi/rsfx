# rsfx

Pure Rust-based language with typed effects, linear resources, and verifiable contracts.

`rsfx` extends Rust with explicit effect tracking (`uses { ... }`), 1-to-1 linear resources (`#[linear]`), module-level architecture contracts (`#[allow_effects]`, `#[deps]`, `#[owns]`, `#[no_alloc]`), deterministic property-based testing (`#[property]`), and optional Verus lowering (`#[verify]`), compiling down to standard Rust.

The architecture rules are in `arch-lint.toml` and run with `cargo test`.

## License

Licensed under either of [Apache License, Version 2.0](LICENSE-APACHE) or [MIT license](LICENSE-MIT) at your option.
