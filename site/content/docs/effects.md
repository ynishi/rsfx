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

## Items of an `extern` block

A call of a `fn` of an `extern` block that stands in a module asks for `Ffi`, and a use of a `static` of one for `Static`. It is the same with `safe` before it, which speaks of memory safety and of nothing else that the function may do:

```rust
unsafe extern "C" {
    safe fn abs(n: i32) -> i32;
    safe static environ: usize;
}

fn distance(n: i32) -> i32 with { Ffi } { abs(n) }

fn variables() -> usize with { Static } { environ }
```

No effect is asked for by the items of an `extern` block that stands in the body of a function, or that a macro makes.

## `impl` methods and higher-order closures

Effect propagation works across inherent `impl` methods and closures marked with `with ||`:

{{< file-example "retry_loop.rsfx" >}}

## Multi-file modules

Standard Rust `mod` declarations resolve `.rsfx` submodules (`ports.rsfx`, `usecase.rsfx`, etc.) and share `#[effect]` traits, effect aliases, and `#[linear]` types across files. See `examples/multi_mod/` for a runnable multi-file example.

The name of an effect is there once in a program: a second `#[effect]` declaration of it is an error that names both places (`E0114`). Only declarations in modules of one path that say the same, as where `#[cfg(..)]` chooses one of them, count as one.

## An effect of your own with the name of a built-in one

`rsfx` has names of its own for what functions do outside of the program: `Console`, `FS` (or `Fs`), `Clock`, `Net`, `STM` (or `Stm`), `Async`, `Blocking`, `Alloc`, `Env`, `Process`, `Thread`, `Random`, `Static` and `Ffi`. An `#[effect]` trait or struct may have one of these names, and is then another effect. The name alone stands for yours, and declaring it does not allow the standard library:

```rust
#[effect]
trait Clock { fn now(&self) -> u64; }

fn stamp() -> u64 with { Clock } { Clock::now() }

fn wall() -> std::time::SystemTime with { std::Clock } { std::time::SystemTime::now() }
```

`std::Clock` is the one of `rsfx`, written in `{ .. }` like any other effect. `stamp` does not have it, so that a call of `std::time::SystemTime::now()` in it is `E0101`. A handler (`impl Clock for ..`) calls the standard library as any handler does, and a function that it calls and that reads the clock declares `with { std::Clock }`. A type parameter of a function takes a name in the same way.

Where nothing in the program has the name, `Clock` and `std::Clock` are the same. What is forbidden of a built-in effect (`STM` with I/O, `Blocking` in `async`, `Alloc` under `#[no_alloc]`) is forbidden of yours too, by its name.

What an effect is may hang on the platform. How `rsfx` looks at `#[cfg(...)]` is told in [Platforms & Features](../platforms-and-features/).
