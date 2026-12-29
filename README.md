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

3. **Module & Resource Contracts (`#[allow_effects]`, `#[deps]`, `#[owns]`, `#[seal_fields]`, `#[no_alloc]`)**
   Module attributes enforce dependency direction, aggregate ownership roots, fields left to one module, effect ceilings, contract coverage (`#[require_contracts]`), and allocation-free hot paths statically.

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

## Quick Start

```sh
# Type-check effects, linear resources, contracts, and rustc borrow rules
cargo run -q -p rsfx -- check examples/approval_workflow.rsfx

# Compile and run an .rsfx program
cargo run -q -p rsfx -- run examples/hello.rsfx

# Run deterministic property-based tests and automatic contract checks
cargo run -q -p rsfx -- test examples/pbt_chemistry.rsfx

# Inspect lowered Rust or selective Verus proof obligations
cargo run -q -p rsfx -- emit-rust examples/clock.rsfx
cargo run -q -p rsfx -- emit-verus examples/verified_math.rsfx

# Link external crates from a Cargo.toml
cargo run -q -p rsfx -- --manifest-path path/to/Cargo.toml check path/to/main.rsfx
```

See `examples/` for runnable samples covering effects, linear protocols, multi-file modules, module architecture contracts, async safety, `#[no_alloc]`, PBT, and Verus lowering.

## Documentation & Architecture

- Detailed contracts, CLI usage, and module documentation live in RustDoc (`cargo doc --no-deps`).
- Repository architecture rules live in `arch-lint.toml` and run as part of `cargo test`.

## License

Licensed under either of [Apache License, Version 2.0](LICENSE-APACHE) or [MIT license](LICENSE-MIT) at your option.
