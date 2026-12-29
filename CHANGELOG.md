# Changelog

All notable changes to this project are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to
[Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

### Added

- `#[linear(ghost)]`, also with `or_error`: a linear struct that holds nothing at run time, such as the proof that a step was taken. `rsfx check` reports a field of it that is something at run time, and an `impl Drop` (`E0205`) (#35).
- `rsfx check` warns of a `requires` or `ensures` that says nothing (`W0401`): it is always `true`, is `requires false`, or references no parameter, `self`, `const` generic, or `result`. Such a contract no longer satisfies `#[require_contracts]` (`E0403`) (#30).
- `#[no_contract = "<reason>"]` as the opt-out of a function or method from `#[require_contracts]` (`E0407`, `W0402`) (#30).
- `covers <expr>` beside `requires` and `ensures`: `rsfx test` fails (`UNCOVERED`) unless at least one case that passes meets it, and says how many did. It is no promise, so generated Rust and Verus leave it out (#33).
- `#[no_swallow]` on a module, function, or method: `rsfx check` rejects what silently discards the error of a `Result` (`E0408`), with `#[allow_swallow = "<reason>"]` as the opt-out of a function or method (`E0409`, `W0403`) (#32).
- `#[no_wildcard_match]` on a module, function, or method: `rsfx check` rejects a catch-all `match` arm that hides variants of an enum of the program, and names them (`E0410`), with `#[allow_wildcard_match = "<reason>"]` as the opt-out of a function or method (`E0411`, `W0404`) (#34).
- `#[seal_fields(Type::field, ...)]` on a module: `rsfx check` rejects a use of the field of a value, or a pattern that looks at it, outside of that module (`E0412`), and warns where it cannot tell whose field it is (`W0405`). `E0413` reports an attribute that names no field of a struct, or one that another module seals (#36).

### Changed

- A `#[linear]` struct is used up where a pattern takes it apart (`let Token { id } = token;`), which the generated Rust moves to a variable first: rustc refuses to use `token` again (`E0382`), where it only copied what is bound. Write `token.id` to read a field and keep the value. This holds also where the pattern can fail or stands inside of another one (a `match` with a `_` arm, a tuple, `Some(Token { id })`), on the way on which it matched: the pattern receives the struct, and the body takes it apart (#35, #50). Where `rsfx` does not know that Rust would allow this, and that nothing is dropped sooner, the pattern stays as it is, and a second use is not refused yet; the page "Linear Resources & Protocols" of the documentation lists these places. A closure that takes a linear struct of its surroundings apart so can be called once only (`FnOnce`). Where more conditions follow the pattern, the value is taken before they are asked (`if let Some(Token { id }) = token && id > 3 { .. } else { spend(token) }` is refused), while an arm whose guard does not hold has taken nothing.
- `rsfx test` says `SMOKE` rather than `PASS` of a function that ran without a panic but has nothing of substance to hold to, and counts the two apart (#30).
- Hold the names of the built-in effects, and of those `rsfx` gives to the standard library, in one place (#24).
- A name in `with { .. }`, in an effect alias or in `#[allow_effects(..)]` that is no effect and no alias is `E0103`, where it was taken for an effect of that name; declare it, as with `#[effect] trait Marked {}` (#42).
- `E0103` is also said of an effect with a path (`with { ports::Store }`), which is written by its name alone, and of a type parameter of an `impl` or a trait; one of the function is still an effect (#42).
- In `{ .. }`, an effect of the program, or one `rsfx` gives to the standard library, comes before an alias of its name in a module that is not around the place (#42).
- A name that stands for two aliases of one path that are not written the same is `E0103`, where the later one won (#42).
- A mark (`mut`, `[1]`, `(A -> B)`) beside the name of an effect alias in `with { .. }`, in an effect alias or in `#[allow_effects(..)]` is `E0103`, where it was dropped; write it at the effects in the alias. `with { mut Store }` next to `type Store = { mut Store };` was accepted, as the alias comes first and has the `mut` itself: write `with { Store }` (#47).
- Two `#[effect]` declarations that stand for one effect are `E0114`, which names both places and is all that `rsfx check` then says: in modules of two paths, written as `Fs` and `FS`, or saying something else in modules of one path. What was known of the later one won, and a program that was accepted so is refused (#48).
- With `--manifest-path`, take the `Cargo.lock` that stands beside the manifest of the workspace, or of a package in no workspace, rather than the nearest one above, and report it when it cannot be copied.

### Fixed

- Take the name of a `#[linear] struct Proof;` in a pattern (`let Proof = proof;`) for what takes it apart, and not for a new variable that is lost (`E0201`) (#35).
- Report no `E0201` on the other way of a pattern that takes a struct apart in an `Option` or a `Result` (`if let Some(Token { id }) = token`) (#35).
- Settle the names of effects and aliases once, on the whole program: an alias of another file is found, one that more than one module has is said wherever it is written, an alias in an alias is opened to any depth from the module that declares it, one that leads back to itself is `E0103`, and `with a::Alias` is read (#42).
- Read a contract that calls something whose name ends in the word of a clause, such as `requires s.starts_with("a")` (#33).
- Report no `E0201` for a linear payload that is taken apart whole by a tuple, a reference, an or-pattern, or `x @ _` (`Some((a, b))`) (#34).
- Accept inner attributes (`#![allow(..)]`) at the start of the body of a function with `requires`, or of a trait method with `ensures`, and keep the inner doc comments behind them (#22).
- Let lint attributes, `#[target_feature]` and `#[track_caller]` hold for the body of a function with `ensures`, too, which stands in a generated function (#22).
- Show what Verus says in plain text, and its errors about no line, when `rsfx verify` fails (#23).
- With `--manifest-path`, accept dependencies and an edition that a package inherits from its workspace, a crate listed in both `[dependencies]` and `[dev-dependencies]`, `[dependencies.<name>]` tables, and names that contain `path` (#25).
- Say that a `#[mock(..)]` that cannot be read is malformed (`E0103`), where it was taken for a mock of nothing, and refuse one with type arguments (`#[mock(Clock<u8>)]`), which were dropped (#40).
- Report `E0202` for a `#[linear]` struct with an `impl Clone` or `impl Copy` of its own, and for a `derive` of either under another name that a `use` gives it (#51).
- Report `E0205` for an `impl Drop` of a ghost that is there by `use ..::*`, by a `use .. as` or a `type` inside of a function, in a `const` of an `impl`, or for `(Ghost)`. Report it no longer for a `Drop` of the program that is there by `use ..::*` or declared in a function, for another struct of the same name declared there, or for a field of a ghost that is there by `use ..::*` (#51).

## [0.2.1] - 2026-12-27

### Fixed

- Follow a `use` behind a `use ..::*` only where the glob, and every glob before it, can see it, also for a `use ..::*` inside of a function. A private `use` was followed as if it were public, so that an `impl Drop` for a `#[linear(ghost)]` struct was not reported (`E0205`) where such a `use` had a trait of the program named `Drop`, among other places (#54).
- Keep `///` and `/** */` doc comments on the members of `impl` blocks in the Rust that `rsfx` generates, on the public function when a method has contracts (#16).
- Keep block doc comments (`/** */`, `/*! */`) on items and modules (#17).
- Keep inner doc comments at the start of an `impl` block, and report an error with its line, instead of dropping the text, for a doc comment there that documents nothing, an inner doc comment behind the members of an `impl` block or behind the outer doc comment of one, and an inner doc comment behind an attribute (#18).
- Put the inner doc comments of a function body ahead of the `assert!` of its `requires`, so that the generated Rust compiles (#19).
- Report `E0202` for a `#[linear]` struct only when it derives `Clone` or `Copy`, not when a doc comment uses either word.
- Leave no line of blanks where a mark of `rsfx` (`#[linear]`, `#[effect]`, `#[mock]`, `#[transition]`) was taken out.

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
