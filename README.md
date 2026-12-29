# rsfx

Pure Rust-based language with typed effects, linear resources, and verifiable contracts.

`rsfx` extends Rust with explicit effect tracking, 1-to-1 linear resources, module-level architecture contracts, and executable specifications, lowering verified `.rsfx` programs directly to standard Rust (and selectively to Verus proof targets) so `rustc`'s ownership, borrow checker, and ecosystem work unchanged.

## Core Concepts

```text
.rsfx source (Pure Rust + effects, linear types, module contracts, requires/ensures)
  |
  +---> Layer 1 (Static, proof-free)
  |       Effects, mutability, linear 1-to-1 consumption, protocols,
  |       module boundaries, no-alloc zones, and `rustc` borrow checking.
  |
  +---> Layer 2 (Gradual verification)
          Plain-Rust runtime contracts, deterministic property testing (`rsfx test`),
          and selective lowering of pure contracted functions to `verus! { ... }`.
```

1. **Explicit Effects & Capability Passing (`#[effect]`, `with`, `using`)**
   Side effects are declared on function signatures (`with { Clock, mut Store }`) and discharged by scoped handlers (`using`). Pure functions (`with {}`) cannot perform undeclared I/O, mutate globals, or call effectful operations.

2. **Linear Resources & Protocols (`#[linear]`, grades, transitions)**
   Linear values must be consumed exactly once across every branch, `?` early return, and `.await` boundary. Graded effects (`Effect[n]`) and indexed transitions (`Effect(A -> B)`) enforce protocol discipline at compile time. `#[linear(ghost)]` marks a proof token that holds nothing at run time.

3. **Module & Resource Contracts (`#[allow_effects]`, `#[deps]`, `#[owns]`, `#[seal_fields]`, `#[no_swallow]`, `#[no_wildcard_match]`, `#[no_alloc]`)**
   Module attributes enforce dependency direction, aggregate ownership roots, fields left to one module, effect ceilings, contract coverage (`#[require_contracts]`), errors that are not dropped, `match`es without a catch-all, and allocation-free hot paths statically.

4. **Gradual Verification (`requires` / `ensures` / `covers`, `#[property]`, Verus)**
   Contracts are plain Rust expressions, with one word more (`old(..)`, a value from before the call): checked at runtime (`requires` / debug `ensures`), exercised automatically by deterministic property-based testing (`rsfx test`), and selectively lowered to `verus!` for SMT proofs (`rsfx emit-verus` / `rsfx verify`). A `covers` clause is for `rsfx test` alone: it fails when no passing case meets the condition.

## Minimal Example

```rust
#[linear]
struct ApprovalToken {
    doc_id: u64,
}

#[effect]
trait Clock {
    fn now(&self) -> u64;
}

#[effect]
trait AuditLog {
    fn append(&mut self, channel: &str, token: ApprovalToken, at: u64) -> u64;
}

type PublishWrite = { Clock, mut AuditLog[1] };

fn publish(channel: &str, token: ApprovalToken) -> u64
    with PublishWrite
    requires !channel.is_empty()
{
    let at = Clock::now();
    AuditLog::append(channel, token, at)
}
```

## Install

`rsfx` is built with Rust 1.95 or later, and calls the `rustc` in your `PATH` (or `cargo`, with `--manifest-path`).

```sh
# With cargo
cargo install rsfx --locked

# Or with mise, for yourself
mise use -g cargo:rsfx

# Or with mise, for one project: the version stands in its mise.toml
mise use --pin cargo:rsfx
```

`rsfx verify` also needs [Verus](https://github.com/verus-lang/verus) in your `PATH`; nothing else does.

## Quick Start

With a checkout of this repository, for its `examples/`:

```sh
# Type-check effects, linear resources, contracts, and rustc borrow rules
rsfx check examples/approval_workflow.rsfx

# Compile and run an .rsfx program
rsfx run examples/hello.rsfx

# Run deterministic property-based tests and automatic contract checks
rsfx test examples/pbt_chemistry.rsfx

# Inspect lowered Rust or selective Verus proof obligations
rsfx emit-rust examples/clock.rsfx
rsfx emit-verus examples/verified_math.rsfx

# Link external crates from a Cargo.toml
rsfx --manifest-path path/to/Cargo.toml check path/to/main.rsfx
```

## Documentation

- [Guide](https://ynishi.github.io/rsfx/docs/): the concepts above in full, with examples that run.
- [Changelog](CHANGELOG.md): what is new, and what to change when you upgrade.
- [Contributing](CONTRIBUTING.md): how to build and test `rsfx` itself. Its design is in the RustDoc (`cargo doc --no-deps --open`).

## License

Licensed under either of [Apache License, Version 2.0](LICENSE-APACHE) or [MIT license](LICENSE-MIT) at your option.
