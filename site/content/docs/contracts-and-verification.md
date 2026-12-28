---
title: Module Contracts & Verification
weight: 4
---

Beyond single functions, `rsfx` checks architecture boundaries at the module level and supports gradual verification from runtime checks to SMT proofs.

## Module architecture contracts

Attach `#[allow_effects(...)]`, `#[deps(...)]`, `#[owns(...)]`, and `#[require_contracts]` to `mod` declarations to enforce layering and aggregate boundaries at compile time:

{{< file-example "arch_contracts/main.rsfx" >}}

## Allocation-free hot paths (`#[no_alloc]`)

Mark performance-critical modules or functions with `#[no_alloc]` to reject heap allocations statically:

{{< file-example "sim_hotpath.rsfx" >}}

## Deterministic property-based testing (`rsfx test`)

Contracts (`requires` / `ensures`) are plain Rust. `rsfx test` runs `#[property]` functions with seeded deterministic generators, automatic shrinking, branch reachability reporting, `#[mock(Effect)]` test handlers, and automatic testing of `ensures` clauses:

{{< file-example "pbt_chemistry.rsfx" >}}

Run it with:

```sh
rsfx test examples/pbt_chemistry.rsfx
```

A test may pass though every input took the same way, such as a parser that refused them all. `covers <expr>`, written beside `requires` and `ensures`, names a condition that at least one passing case has to meet (`covers result.is_ok()`); when none does, `rsfx test` says `UNCOVERED` and fails. It is a plain Rust expression over the arguments and `result`. It is no promise to callers: it is left out of `emit-rust`, `build`, `run`, and Verus, and does not satisfy `#[require_contracts]`.

## Selective Verus lowering

Pure functions with `requires` / `ensures` can be selectively lowered into `verus! { ... }` blocks while leaving I/O adapters outside:

{{< file-example "verified_math.rsfx" >}}

Inspect or run Layer 2 proofs:

```sh
rsfx emit-verus examples/verified_math.rsfx
rsfx verify examples/verified_math.rsfx
```
