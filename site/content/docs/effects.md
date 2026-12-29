---
title: Effects & Capabilities
weight: 2
---

In `rsfx`, side effects are declared as traits annotated with `#[effect]`. Functions specify which effects they require in a `with { ... }` clause, and callers supply concrete handlers with `using`.

## Defining and discharging an effect

{{< file-example "clock.rsfx" >}}

`rsfx` lowers capability passing directly to Rust references (`&dyn Trait` / `&mut dyn Trait`), so there is no custom runtime and standard `rustc` borrow checking applies everywhere.

## Mutable capabilities, grades, and domain aliases

Effect sets can be named with `type Policy = { ... };` to define reusable domain boundaries, including `mut` requirements and exact call counts (`Effect[1]`):

{{< file-example "approval_workflow.rsfx" >}}

The marks (`mut`, `[1]`, `(Open -> Committed)`) are written at the effects in the alias, and not where the alias is used: the name of an alias takes none, in a `with`, in another alias or in `#[allow_effects(..)]` (`E0103`).

## `impl` methods and higher-order closures

Effect propagation works across inherent `impl` methods and closures marked with `with ||`:

{{< file-example "retry_loop.rsfx" >}}

## Multi-file modules

Standard Rust `mod` declarations resolve `.rsfx` submodules (`ports.rsfx`, `usecase.rsfx`, etc.) and share `#[effect]` traits, effect aliases, and `#[linear]` types across files. See `examples/multi_mod/` for a runnable multi-file example.

The name of an effect is there once in a program: a second `#[effect]` declaration of it is an error that names both places (`E0114`). Only declarations in modules of one path that say the same, as where `#[cfg(..)]` chooses one of them, count as one.
