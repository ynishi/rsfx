---
title: Platforms & Features
weight: 8
---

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

## What each command looks at

| Command | What it takes |
|---|---|
| `rsfx check` | every way the `#[cfg(...)]`s can go, or, where there are too many, a choice of them; it says how many |
| `rsfx verify` | the same; it says `VERIFIED` only when it looked at all of them ([more](../verification/#platforms-and-features)) |
| `rsfx test` | what is there on the machine it runs on; the rest is `SKIPPED` |
| `rsfx run`, `rsfx build` | check as `rsfx check` does, and compile for this machine |
