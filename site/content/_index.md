---
title: rsfx
layout: hextra-home
---

{{< hextra/hero-badge link="https://crates.io/crates/rsfx" >}}
  Available on crates.io — v0.2.1
{{< /hextra/hero-badge >}}

<div class="hx:mt-6 hx:mb-6">
{{< hextra/hero-headline >}}
  Pure Rust with typed effects, linear resources, and verifiable contracts.
{{< /hextra/hero-headline >}}
</div>

<div class="hx:mb-12">
{{< hextra/hero-subtitle >}}
  rsfx extends Rust with explicit effect signatures, 1-to-1 linear resources, module architecture contracts, deterministic property-based testing, and selective Verus lowering — compiling directly to standard Rust so rustc's ownership, borrow checker, and crate ecosystem work unchanged.
{{< /hextra/hero-subtitle >}}
</div>

<div class="hx:mb-6">
{{< hextra/hero-button text="Get started" link="docs/getting-started" >}}
</div>

Install from crates.io, with `cargo` or [mise](https://mise.jdx.dev):

```sh
cargo install rsfx --locked
# or
mise use -g cargo:rsfx
```

## Four pillars

{{< hextra/feature-grid >}}
  {{< hextra/feature-card
    title="Explicit Effects"
    subtitle="Declare side effects on function signatures (`with { Clock, mut AuditLog }`) and discharge them with scoped handlers (`using`). Pure functions (`with {}`) cannot perform undeclared I/O."
  >}}
  {{< hextra/feature-card
    title="Linear Resources & Protocols"
    subtitle="Mark resources `#[linear]` to guarantee exact 1-to-1 consumption across every branch, `?` early return, and `.await` boundary. Enforce call counts (`Effect[n]`) and state transitions (`A -> B`)."
  >}}
  {{< hextra/feature-card
    title="Module Architecture Contracts"
    subtitle="Enforce dependency direction (`#[deps]`), aggregate ownership roots (`#[owns]`), fields left to one module (`#[seal_fields]`), effect ceilings (`#[allow_effects]`), contract coverage (`#[require_contracts]`), errors that are not dropped (`#[no_swallow]`), and allocation-free paths (`#[no_alloc]`)."
  >}}
  {{< hextra/feature-card
    title="Gradual Verification"
    subtitle="Write `requires` and `ensures` in plain Rust, with `old(..)` for what was there before the call: checked at runtime, exercised automatically by `rsfx test` (deterministic PBT with shrinking and `#[mock(Effect)]`), and selectively lowered to Verus."
  >}}
{{< /hextra/feature-grid >}}

## A taste of rsfx

{{< file-example "hello.rsfx" >}}

With a checkout of the repository, run it in one command:

```sh
rsfx run examples/hello.rsfx
```
