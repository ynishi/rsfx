---
title: Module Rules
weight: 5
---

An attribute on a `mod` says what the code in it may do, or what is left to it alone. It holds for the modules inside of it, too. `rsfx check` sees to it, so that the shape of a program is no matter of review alone.

| Attribute | What it says |
|---|---|
| [`#[deps(a, b)]`](#layers-and-ownership) | which other modules of the program are used |
| [`#[allow_effects(A, mut B)]`](#layers-and-ownership) | which effects a function may have |
| [`#[owns(Root, Child)]`](#layers-and-ownership) | which types are made by this module alone |
| [`#[seal_fields(Type::field)]`](#fields-left-to-one-module-seal_fields) | which fields are used by this module alone |
| [`#[require_contracts]`](#rules-for-the-functions-of-a-module) | every public function has a contract |
| [`#[no_swallow]`](#errors-that-are-dropped-no_swallow) | no error is dropped without a word |
| [`#[no_wildcard_match]`](#catch-all-arms-no_wildcard_match) | no `match` hides a variant |
| [`#[no_alloc]`](#allocation-free-hot-paths-no_alloc) | nothing is allocated on the heap |

## Layers and ownership

{{< file-example "arch_contracts/main.rsfx" >}}

**`#[deps(...)]`** lists the modules of the program that this one may use; `#[deps()]` allows none. What counts is the first module a path leads into that is not free. Free are the module with the attribute, those inside of it and those around it, up to the root; crates and `std` need no entry either. To use another module that the list does not have is `E0402`: in a `use` of any form, in the head or the body of a function, in a type, a contract or the arguments of a macro, and in a `macro_rules!` of the module. The list names a module by its last name.

A path is followed through the `use`s of the modules around: where the root has `use low::f;`, both `crate::f` and the `f` that `use super::*;` brings lead to `low`. What a listed module says again with `pub use` counts as its own. A `use` that leads outside is reported once for each list, at the `use`.

A module with no `#[deps(...)]` on it or around it may use all. A module inside is held to its own list and to each list around it, so that its own list can narrow what is allowed, and not widen it. Where a list of a module around refuses, the message says which module that is:

```rust
#[deps()]
mod app {
    #[deps(low)]
    pub mod inner {
        pub use crate::low::f; // E0402: not listed in `#[deps(...)]` of `app`
    }
}
```

What is free is told for each list by itself: two modules inside of `app` need no entry in the list of `app`, but one that has a list of its own has to list the other to use it. What only one module of a layer is to use has to go to a module outside of the layer: a name in the outer list is there for each module inside that has no narrower list of its own.

Not looked at are the names of effects (`with { Store }`), attributes, what `quote!` is given, paths that start with `::` or with the name of an `extern crate self as me;`, and what only a macro of another crate makes.

**`#[allow_effects(...)]`** is the ceiling of the effects: a function that declares another one is `E0401`, also where it is private. `Store` alone allows no `mut Store`; write `mut Store`, or the name of an alias that has it. `#[allow_effects()]` keeps a module pure. As a function has to declare what it does (`E0101`), nothing goes past it unseen.

**`#[owns(...)]`** names an aggregate: one root, and the types it is made of. Which is the root is read from the fields: it is the one that no other of them holds. To make one of the others outside of the module is `E0405`, so that they come into being through the module alone:

```rust
#[owns(Order, Line)]
mod order {
    pub struct Order { pub lines: Vec<Line> }
    pub struct Line(pub u8);
}

fn add() {
    let line = order::Line(1); // E0405
}
```

A list with two roots or none, or with types that hold each other in a circle, is `E0406`.

## Fields left to one module (`#[seal_fields]`)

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

What counts as a contract that says something is told in [Contracts & Testing](../contracts-and-testing/#contracts-that-say-nothing).

### Errors that are dropped (`#[no_swallow]`)

These are refused of a `Result`: `.ok()`, `.unwrap_or(..)`, `.unwrap_or_default()`, `.unwrap_or_else(..)`, `let _ = ..`, a `match` with an arm that passes over the error (`Err(_) => 0`), and an `if let Ok(..) = ..` without an `else`. Hand the error on with `?`, or do something with it in `Err(e) => ..`. The same of an `Option` is free.

### Catch-all arms (`#[no_wildcard_match]`)

Rust asks for every variant of an enum in a `match`, until there is a `_ => ..`: a variant that is added later goes there without a word. The error names the variants that the arm hides; write them out. This holds for enums of the program, and not for those of other crates. An arm with a guard, a `_` in a part of a pattern (`(Token::Ident, _)`), `if let` and `matches!` are free.

## Allocation-free hot paths (`#[no_alloc]`)

Mark performance-critical modules or functions with `#[no_alloc]` to reject heap allocations statically:

{{< file-example "sim_hotpath.rsfx" >}}

A call of a function that allocates is refused, too, however far down it does, and the error names the way there:

```text
error[E0404] main.rsfx:2: function `a` is marked `#[no_alloc]` and cannot call `super::slow`, which allocates: `slow` -> `vec!` (main.rsfx:3)
```

`rsfx` does not follow a handler behind its effect, a closure that is handed in, or an operator, and knows of other crates only the common names that allocate.
