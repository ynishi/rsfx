---
title: Getting Started
weight: 1
---

## Installation

`rsfx` is built with Rust 1.95 or later, and calls the `rustc` in your `PATH` whenever it checks, builds or tests a program. With `cargo`:

```sh
cargo install rsfx --locked
```

Or with [mise](https://mise.jdx.dev), which also builds it with `cargo`. `-g` installs it for your user account. With `--pin`, and without `-g`, mise writes the version into the `mise.toml` of the project, so that everyone who works on the project uses the same version:

```sh
mise use -g cargo:rsfx
mise use --pin cargo:rsfx
```

Or build from a local checkout:

```sh
cargo install --path . --locked
```

`rsfx --version` prints the installed version.

`rsfx verify` runs [Verus](https://github.com/verus-lang/verus), which must be in your `PATH`. No other command needs it.

## Your first `.rsfx` program

Save the following as `hello.rsfx` (also available in `examples/hello.rsfx`):

{{< file-example "hello.rsfx" >}}

Here:

- `greet` declares `with {}` (pure: no side effects allowed) and `requires !name.is_empty()`.
- `main` declares `with { Console }`, permitting `println!`.

## Check, run, and inspect

```sh
# Static effect, linearity, contract, and rustc borrow checks
rsfx check hello.rsfx

# Compile and run
rsfx run hello.rsfx

# Inspect the lowered standard Rust output
rsfx emit-rust hello.rsfx
```

## Format

`rsfx fmt` formats a file and the module files that it includes. `rustfmt` lays out the Rust, with the `rustfmt.toml` that applies to the file, and `rsfx` lays out its own syntax.

```sh
rsfx fmt hello.rsfx           # format in place
rsfx fmt hello.rsfx --check   # change nothing, and fail if a file is not formatted
```

A lone `with` stays on the line of the signature if it fits. Otherwise each clause is on a line of its own. If one file cannot be formatted, no file is changed. An expression with a comment inside it, or with a string that does not fit on a line, may stay as written, as `rustfmt` does for Rust.

## Running property and contract tests

`rsfx test` runs deterministic property-based tests (`#[property]`) and automatically tests functions that declare `ensures` or `covers` contracts:

```sh
rsfx test examples/pbt_chemistry.rsfx
```

The `examples/` are in the [repository](https://github.com/ynishi/rsfx/tree/main/examples).

Use `--cases <n>`, `--seed <u64>`, or `--json` for reproducible CI runs.

A test passes also if the contract is too weak to detect a mistake. `rsfx mutate` finds such contracts: it changes the program in one place at a time, and reports the changes that no test detects:

```sh
rsfx mutate examples/custom_generator.rsfx
```

See [Contracts & Testing](../contracts-and-testing/#mutation-testing-rsfx-mutate).
