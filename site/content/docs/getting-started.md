---
title: Getting Started
weight: 1
---

## Installation

Install the `rsfx` compiler binary from crates.io (requires a Rust toolchain with `rustc` in `PATH`):

```sh
cargo install rsfx
```

Or build from a local checkout:

```sh
cargo install --path .
```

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

## Running property and contract tests

`rsfx test` runs deterministic property-based tests (`#[property]`) and automatically exercises functions that declare `ensures` or `covers` contracts:

```sh
rsfx test examples/pbt_chemistry.rsfx
```

Use `--cases <n>`, `--seed <u64>`, or `--json` for reproducible CI runs.
