# Changelog

All notable changes to this project are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to
[Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

## [0.2.0] - 2026-12-27

### Added

- `#[mock(Effect)]` handler wiring for `rsfx test`, skippable property inputs (`Option<bool>`), branch reachability reporting, and deduplicated `rsfx check` diagnostics alongside `rustc` type errors (#1, #3).
- Capability passing for generic `F: Fn` / `FnMut` / `FnOnce` closure parameters (inline bounds and `where` clauses) with automatic pure-closure adaptation (#5, #9).
- Support for `with { ... }` clauses on default methods (methods with a body) inside `#[effect] trait` definitions (#6, #10).
- Effect checking when tracked std I/O resource values (such as `&mut File`, `&mut TcpStream`, `&mut Command`) are passed to unknown/external functions or methods (#7, #11).
- `rsfx test` generator support for single-type-parameter `Result<T>` aliases (e.g. `anyhow::Result<T>`, `std::io::Result<T>`), `std::io::Error`, and shared-reference-returning functions (`&str`, `&[T]`, `&T`) (#8, #12).
- Hugo + Hextra documentation site under `site/` with direct example mounting and manual GitHub Pages deployment (#2, #4).

### Fixed

- Avoid emitting a blank line between outer `///` doc comments and `#[effect] trait` / `#[linear]` / `#[effect] struct` items (`clippy::empty_line_after_doc_comments`) while preserving exact source line mappings (#13, #14).

## [0.1.0] - 2026-12-27

### Added

- Initial public release of `rsfx`: Pure Rust-based compiler with typed effects (`#[effect]`, `with`, `using`), linear resources (`#[linear]`), graded/indexed protocols, module architecture contracts (`#[allow_effects]`, `#[deps]`, `#[owns]`, `#[no_alloc]`, `#[require_contracts]`), deterministic property-based testing (`rsfx test`), selective Verus lowering (`emit-verus` / `verify`), and Cargo `--manifest-path` integration.
