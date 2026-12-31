---
title: Platforms & Features
weight: 8
---

The same source is a different program on each platform and with each set of enabled features. `rsfx` calls each of them a configuration. It checks every configuration, regardless of the machine it runs on, and reports the configuration where an error occurs:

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

Target predicates (`unix`, `target_os = "linux"`, ...) are true in the combinations that occur on targets known to `rustc`. Every other predicate (`test`, `feature = "a"`) is independently true or false. With `--manifest-path`, enabling a feature also enables the features it activates.

**Configurations that cannot compile are skipped.** These are configurations in which a `compile_error!` remains, or in which a name has a duplicate definition. A duplicate definition may be a mistake, so `rsfx` reports it on its own line, unless a `compile_error!` already excludes the configuration:

```text
where `feature = "a"` and `feature = "b"`: `Entry` is defined more than once (main.rsfx:9), so this configuration is treated as invalid
```

**An unresolved name makes a configuration doubtful.** A crate for unix and windows has no `imp` on any other target. `rsfx` checks that configuration too, but an error that occurs only there is a warning, which names the unresolved name. Declare which targets the crate supports, and `rsfx` skips the others:

```rust
#[cfg(not(any(unix, windows)))]
compile_error!("this crate is for unix and windows");
```

**The generated Rust is a single source.** `rsfx` keeps the `#[cfg(...)]` attributes, so the one generated source must be correct in every configuration. No such source exists when a name needs a capability in one configuration and none in another, or names a `#[linear]` struct that is destructured in only one configuration. This is `E0105`: qualify the call with the module (`unix_clock::read()`) under a `#[cfg(...)]` on the statement, or write the function once for each configuration.

**Code that is in no configuration** is not checked, and gives the warning `W0406`: `#[cfg(all(unix, windows))]` is true on no target. `rsfx` does not warn about `#[cfg(any())]`. If no configuration can compile, there is nothing to check, and that is `E0115`.

With many independent predicates, there are too many configurations to check them all. (Features that a `compile_error!` makes mutually exclusive give only as many configurations as there are features.) `rsfx check` then selects a subset that covers every combination of values of any three predicates and includes every piece of code at least once, and reports how many configurations it checked.

`rsfx` does not evaluate `cfg_attr(...)` or `cfg!(...)`: it treats all the code they select between as compiled. An `#[effect]` trait cannot take a `#[cfg(...)]` itself; put it on an enclosing module.

## Macro arguments

A `#[cfg(...)]` in the arguments of a macro invocation in a body is evaluated like any other if `rsfx` knows what the macro does with it:

```rust
println!("{}", {
    #[cfg(windows)]
    let id = windows_id();
    #[cfg(not(windows))]
    let id = 0;
    id
});
```

- For a macro of the standard library that takes expressions, such as `println!`, `assert_eq!`, `vec!`, `matches!` or `pin!`, the excluded code is not checked.
- For a `macro_rules!` of the program, `rsfx` expands the invocation with and without the excluded code. If both give the same result, that code is not checked. Otherwise, for example if the macro drops the attribute and keeps the code, `rsfx` checks what [the expansion has](../effects/#macro-expansion) of the arguments.
- For any other macro, all of the arguments are checked in every configuration. This includes a macro of another crate, and a name of the standard library that a `use` imports from elsewhere (`use other::assert;`). If a macro invocation or a `macro_rules!` has a `use` that `rsfx` cannot parse, such as `use $path;`, any name may be such an import, so write the path of the macro: `std::println!`. Otherwise, move the `#[cfg(...)]` out of the arguments: bind the value with `let` first.

In a contract, the excluded code is not checked for a `macro_rules!` of the program that keeps the attribute or drops the code. For any other macro, all of the arguments are checked there.

## Configurations each command handles

| Command | Configurations |
|---|---|
| `rsfx check` | every configuration, or, where there are too many, a subset of them; it reports how many |
| `rsfx verify` | the same; it reports `VERIFIED` only when it verified all of them ([more](../verification/#platforms-and-features)) |
| `rsfx test` | the one of the machine it runs on; the rest is `SKIPPED` |
| `rsfx mutate` | the one of the machine it runs on; a function of the rest is `NO COVERAGE` |
| `rsfx run`, `rsfx build` | check as `rsfx check` does, and compile for this machine |
