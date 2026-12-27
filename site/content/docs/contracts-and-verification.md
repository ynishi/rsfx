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

## Selective Verus lowering

Pure functions with `requires` / `ensures` can be selectively lowered into `verus! { ... }` blocks while leaving I/O adapters outside:

{{< file-example "verified_math.rsfx" >}}

Inspect or run Layer 2 proofs:

```sh
rsfx emit-verus examples/verified_math.rsfx
rsfx verify examples/verified_math.rsfx
```
