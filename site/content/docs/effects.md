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

## Code for some platforms or features (`#[cfg(...)]`)

One text is a program of its own on each platform, and with each choice of the features. `rsfx` looks at every one of them, whatever it is run on, and says where something is wrong:

```rust
#[cfg(unix)]
use unix_clock::read;      // needs `Clock`
#[cfg(not(unix))]
use fixed_clock::read;     // needs nothing

pub fn stamp() -> u64 { read() }
```

```text
error[E0101] main.rsfx:6: function `stamp` calls function `read` requiring effect `Clock`, which is neither declared in `with { ... }` nor provided by `using Clock = ...` (where `unix`)
```

Predicates about the target (`unix`, `target_os = "linux"`, ...) hold together as they do on a target that `rustc` knows, and every other one (`test`, `feature = "a"`) holds or does not. With `--manifest-path`, a feature comes with those it switches on.

**What cannot be compiled is left out.** That is where a `compile_error!` is left, and where one name is there twice. The second is said in a line of its own, as it may be a mistake, unless a `compile_error!` rules the choice out:

```text
where `feature = "a"` and `feature = "b"`: `Entry` is there twice (main.rsfx:9), so that this is taken for no program
```

**A name that is missing is a doubt.** A crate for unix and windows has no `imp` on any other target. `rsfx` looks at that way, too, but what is wrong there alone is a warning, which names what is missing. Say which targets the crate is for, and it is not looked at:

```rust
#[cfg(not(any(unix, windows)))]
compile_error!("this crate is for unix and windows");
```

**The generated Rust is one text.** `rsfx` keeps the `#[cfg(...)]`s, and one text has to be right for all of them. Where a name needs a capability in one case and none in another, or stands for a `#[linear]` struct that is taken apart in one case alone, there is no such text. This is `E0105`: name the module (`unix_clock::read()`) under a `#[cfg(...)]` at the statement, or write the function once for each case.

**Code that is in no program** is not looked at, and gives the warning `W0406`: `#[cfg(all(unix, windows))]` holds on no target. It is not said of `#[cfg(any())]`. Where nothing is left that can be compiled, there is nothing to look at, and that is `E0115`.

With many predicates that do not hang on each other there are too many choices to look at all. (Features of which a `compile_error!` allows one at a time are as many choices as there are features.) `rsfx check` then takes so many that every three predicates are seen together in each way they can go, and every piece of code at least once, and says how many it looked at.

A `cfg_attr(...)` and a `cfg!(...)` are not followed: what they choose between is taken to be there. An `#[effect]` trait takes no `#[cfg(...)]` itself; put it on a module around the trait.
