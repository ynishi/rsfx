---
title: Module Contracts & Verification
weight: 4
---

Beyond single functions, `rsfx` checks architecture boundaries at the module level and supports gradual verification from runtime checks to SMT proofs.

## Module architecture contracts

Attach `#[allow_effects(...)]`, `#[deps(...)]`, `#[owns(...)]`, `#[seal_fields(...)]`, and `#[require_contracts]` to `mod` declarations to enforce layering and aggregate boundaries at compile time:

{{< file-example "arch_contracts/main.rsfx" >}}

### Fields left to one module (`#[seal_fields]`)

Rust ties the visibility of a field to the module that declares its struct. `#[seal_fields(Type::field, ...)]` leaves a field to another module, such as the raw text of a header to the module that says what it means:

{{< file-example "sealed_fields.rsfx" >}}

Only that module, and the modules inside of it, may use the field of a value: `x.field` (to read, borrow, assign, or call a method on) and a pattern that binds or tests it. Anywhere else, the declaring module included, this is `E0412`. To make a value (`Header { name, raw }`) is free to all, as is a pattern that leaves the field out (`..`) or skips it (`raw: _`).

The path is written as seen from inside of the module. A path that leads to no field of a struct of the program, or to a field that another module seals too, is `E0413`.

Fields are told apart by the type of the value, not by their name: `note.raw` of another struct is not affected, even where both structs have the same name in different modules. `rsfx` reads types without the compiler, so there are places where it cannot tell, such as a value behind a `Deref` of your own, the type of a `const`, what a type of another crate gives, or the arguments of a macro it cannot read. A field of the same name as a sealed one gives the warning `W0405` there; write the type (`let x: Type = ...`) to settle it. The more common the name of the field (`body`, `name`), the more of these there are.

Code that `#[derive(...)]` makes is not looked at. A `macro_rules!` counts as code of the module that defines it.

## Rules for the functions of a module

Three more attributes hold for every function and method of a module, and of the modules inside of it. A function that has a reason to be left out says so with an attribute that gives the reason:

{{< file-example "strict_rules.rsfx" >}}

| Rule | What `rsfx check` refuses | Opt-out |
|---|---|---|
| `#[require_contracts]` | a public function without a `requires` or `ensures` that says something (`E0403`) | `#[no_contract = "<reason>"]` |
| `#[no_swallow]` | what drops the error of a `Result` without a word (`E0408`) | `#[allow_swallow = "<reason>"]` |
| `#[no_wildcard_match]` | a catch-all arm that hides variants of an enum of the program (`E0410`) | `#[allow_wildcard_match = "<reason>"]` |

`#[no_swallow]` and `#[no_wildcard_match]` may also stand at a single function or method. An opt-out without a reason is an error (`E0407`, `E0409`, `E0411`), and one that is not needed gives a warning (`W0402`, `W0403`, `W0404`), so that none is left behind.

### Contracts that say nothing

`ensures true` is no contract. `rsfx check` warns (`W0401`) of a clause that is always `true`, of `requires false`, and of one that speaks of no argument, `self`, `const` generic, or `result`. Such a clause does not satisfy `#[require_contracts]`.

### Errors that are dropped (`#[no_swallow]`)

These are refused of a `Result`: `.ok()`, `.unwrap_or(..)`, `.unwrap_or_default()`, `.unwrap_or_else(..)`, `let _ = ..`, a `match` with an arm that passes over the error (`Err(_) => 0`), and an `if let Ok(..) = ..` without an `else`. Hand the error on with `?`, or do something with it in `Err(e) => ..`. The same of an `Option` is free.

### Catch-all arms (`#[no_wildcard_match]`)

Rust asks for every variant of an enum in a `match`, until there is a `_ => ..`: a variant that is added later goes there without a word. The error names the variants that the arm hides; write them out. This holds for enums of the program, and not for those of other crates. An arm with a guard, a `_` in a part of a pattern (`(Token::Ident, _)`), `if let` and `matches!` are free.

## Allocation-free hot paths (`#[no_alloc]`)

Mark performance-critical modules or functions with `#[no_alloc]` to reject heap allocations statically:

{{< file-example "sim_hotpath.rsfx" >}}

## Deterministic property-based testing (`rsfx test`)

Contracts (`requires` / `ensures`) are plain Rust, with one word more: `old(...)`, which is [the value before the call](#the-value-before-the-call-old). `rsfx test` runs `#[property]` functions with seeded deterministic generators, automatic shrinking, branch reachability reporting, `#[mock(Effect)]` test handlers, and automatic testing of `ensures` clauses:

{{< file-example "pbt_chemistry.rsfx" >}}

Run it with:

```sh
rsfx test examples/pbt_chemistry.rsfx
```

A function that ran without a panic, but has nothing that could have failed, is no `PASS`. `rsfx test` says `SMOKE` of it, and counts it apart: give it an `ensures`, let the `#[property]` return a `bool`, or write an `assert!` in it.

A test may pass though every input took the same way, such as a parser that refused them all. `covers <expr>`, written beside `requires` and `ensures`, names a condition that at least one passing case has to meet (`covers result.is_ok()`); when none does, `rsfx test` says `UNCOVERED` and fails. It is a plain Rust expression over the arguments and `result`, in which `old(...)` may stand, too. It is no promise to callers: it is left out of `emit-rust`, `build`, `run`, and Verus, and does not satisfy `#[require_contracts]`.

`rsfx test` runs on the machine it is called on: it tries what the `#[cfg(...)]`s leave there, with the features that `cargo` would switch on, and says `SKIPPED` of the rest.

### The value before the call (`old`)

Of a `&mut` argument, and of a field of `&mut self`, an `ensures` sees what the body left there. `old(<expr>)` is the value `<expr>` had when the function was entered:

{{< file-example "old_values.rsfx" >}}

`<expr>` is evaluated once, after the `requires` held and before the body runs, and only where the `ensures` is checked: in debug builds and in `rsfx test`. It may stand in a `covers` as well.

Only the value of `<expr>` is kept, so an argument that `old(...)` alone speaks of needs no `Clone`. Write what can be kept:

- `old(n)` of an `n: &mut T`, or `old(whole)` of a value that is not `Copy`, takes away what the body needs, and rustc refuses it (`E0382`). Write `old(*n)`, `old(whole.len())`, or `old(whole.clone())`.
- It is evaluated each time the function is entered, whatever stands beside it. `v.is_empty() || old(v[0]) == 1` panics when `v` is empty: write `old(v.first().copied())`.

`E0414` reports an `old(...)` that stands for no such value:

- in a `requires`, which is looked at before the call anyway;
- around `result`, or around another `old(...)`;
- around no expression, or more than one;
- around a name that the same contract binds outside of it (`Some(n) if n == old(n)`): give it another name there;
- in a macro whose arguments `rsfx` cannot read.

A function, a tuple struct, a variant, a `const`, a `static`, or an argument of the program that is named `old` keeps its meaning, as does what a `use` names so, and then there is no `old(...)` of `rsfx` in that place. `rsfx` does not see an `old` that only a `use krate::*;` brings from another crate, or that a macro makes which it cannot expand, such as one of another crate.

A function that takes an argument apart in its head (`(a, b): (u32, u32)`) runs its body in a closure when it has an `old(...)`. A closure cannot give back what it borrows from an argument: `E0113` says so of a `&mut`, and rustc of the rest (`captured variable cannot escape`). Take the argument by a name there.

Verus gets the same meaning: `old(v.len())` is handed to it as `(old(v).len())`, and a `&mut` argument outside of an `old(...)` as `final(v)`. An argument that holds a `&mut` inside of its type (`Option<&mut T>`) has no such form: a function with an `old(...)` of one is `NOT COVERED`.

## Selective Verus lowering

Pure functions with `requires` / `ensures` can be selectively lowered into `verus! { ... }` blocks while leaving I/O adapters outside:

{{< file-example "verified_math.rsfx" >}}

Inspect or run Layer 2 proofs:

```sh
rsfx emit-verus examples/verified_math.rsfx
rsfx verify examples/verified_math.rsfx
```

A contract has to hold wherever the function is compiled. Where the `#[cfg(...)]`s give Verus another program to prove (the page "Effects & Capabilities" says which there are), `rsfx verify` proves each, whatever it is run on, and `rsfx emit-verus` prints each behind a line that says where it is:

```text
error[VERUS] main.rsfx:12: postcondition not satisfied (where `windows`)
```

`VERIFIED` is said only of all of them. With too many choices to look at, `rsfx verify` says in how many a proof was found (`PROVED in 20 of at most 2048 ways ..., and not verified`), and fails. Functions with contracts that hang on fewer features, or a `compile_error!` for the choices that are not meant, bring the number down.

A contract that does not hold on a target for which a name of the program is missing fails `rsfx verify`, too, where `rsfx check` only warns of what is wrong there. The message names what is missing. Say with a `compile_error!` which targets the crate is for.
