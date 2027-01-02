---
title: Module Rules
weight: 5
---

An attribute on a `mod` restricts what the code in it may do, or reserves something for that module alone. It also applies to the nested modules. `rsfx check` enforces it, so the architecture of a program does not depend on code review alone.

| Attribute | What it restricts |
|---|---|
| [`#[deps(a, b)]`](#layers-and-ownership) | which other modules of the program are used |
| [`#[allow_effects(A, mut B)]`](#layers-and-ownership) | which effects a function may have |
| [`#[owns(Root, Child)]`](#layers-and-ownership) | which types only this module constructs |
| [`#[seal_fields(Type::field)]`](#sealed-fields-seal_fields) | which fields only this module accesses |
| [`#[require_contracts]`](#rules-for-the-functions-of-a-module) | every public function has a contract |
| [`#[no_swallow]`](#swallowed-errors-no_swallow) | no error is silently discarded |
| [`#[no_wildcard_match]`](#catch-all-arms-no_wildcard_match) | no `match` hides a variant |
| [`#[no_alloc]`](#allocation-free-hot-paths-no_alloc) | nothing is allocated on the heap |

## Layers and ownership

{{< file-example "arch_contracts/main.rsfx" >}}

**`#[deps(...)]`** lists the modules of the program that this module may use; `#[deps()]` allows none. For each path, `rsfx` checks the first module on the path that is not exempt. Exempt are the module with the attribute, its nested modules, and its enclosing modules up to the root; crates and `std` need no entry either. Using another module that is not in the list is `E0402`: in any form of `use`, in the signature or body of a function, in a type, a contract, or macro arguments, and in a `macro_rules!` of the module. The list names a module by the last segment of its path.

`rsfx` resolves a path through the `use` declarations of the enclosing modules: when the root has `use low::f;`, both `crate::f` and the `f` imported by `use super::*;` resolve to `low`. An item that a listed module re-exports with `pub use` counts as part of that module. A `use` that resolves to an unlisted module is reported once for each list, at the `use`.

A module with no `#[deps(...)]` on it or on an enclosing module may use every module. A nested module must satisfy its own list and the list of every enclosing module, so its own list can narrow what is allowed, but not widen it. When the list of an enclosing module rejects a path, the message names that module:

```rust
#[deps()]
mod app {
    #[deps(low)]
    pub mod inner {
        pub use crate::low::f; // E0402: not listed in `#[deps(...)]` of `app`
    }
}
```

The exemptions are determined separately for each list: two modules nested in `app` need no entry in the list of `app`, but one that has its own list must list the other to use it. If only one module of a layer should use something, that module has to be moved out of the layer: an entry in the outer list is available to every nested module that has no narrower list of its own.

`rsfx` does not check effect names (`with { Store }`), attributes, the arguments of `quote!`, paths that start with `::` or with the name declared by an `extern crate self as me;`, or code that only the expansion of a macro of another crate produces.

**`#[allow_effects(...)]`** is the effect ceiling: a function that declares an effect outside it is `E0401`, even if the function is private. `Store` alone does not allow `mut Store`; write `mut Store`, or the name of an alias that includes it. `#[allow_effects()]` keeps a module pure. A function must declare its effects (`E0101`), so no effect can bypass the ceiling.

**`#[owns(...)]`** names an aggregate: one root, and the types it consists of. `rsfx` infers the root from the fields: it is the type that none of the others contains. Constructing one of the other types outside the module is `E0405`, so only the module constructs them:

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

This applies wherever the code is written: in any function or method, in a contract, in the value of a `const` or of a `static` (also one of `thread_local!`), and in the code that a macro of the program generates. Every variant of an owned enum counts, also one without fields (`Status::Open`), and so does a constructor that is passed on as a function (`.map(Line)`). A pattern, a call of a function of the type (`Item::new(1)`), and a comparison (`status == Status::Open`, `assert_eq!`, `matches!`) do not construct a value. `rsfx` does not check the arguments of a macro of another crate, nor a macro of the program that it cannot expand.

A list with two roots or none, or with types that contain each other in a cycle, is `E0406`.

## Sealed fields (`#[seal_fields]`)

Rust ties the visibility of a field to the module that declares its struct. `#[seal_fields(Type::field, ...)]` restricts a field to another module, such as the raw text of a header to the module that interprets it:

{{< file-example "sealed_fields.rsfx" >}}

Only that module and its nested modules may access the field of a value: with `x.field` (to read, borrow, assign, or call a method on it) or with a pattern that binds or tests it. Anywhere else, including the declaring module, this is `E0412`. Any module may construct a value (`Header { name, raw }`), or use a pattern that omits the field (`..`) or ignores it (`raw: _`).

Write the path as seen from inside the module. A path that does not resolve to a field of a struct of the program, or that resolves to a field that another module also seals, is `E0413`.

`rsfx` distinguishes fields by the type of the value, not by the field name: `note.raw` of another struct is not affected, even when two structs in different modules have the same name. `rsfx` infers types without the compiler, so in some places the type is unknown, such as a value behind your own `Deref` impl, the type of a `const`, a value obtained from a type of another crate, or the arguments of a macro of another crate that it cannot parse. There, a field with the same name as a sealed one gives the warning `W0405`; annotate the type (`let x: Type = ...`) to resolve it. The more common the field name (`body`, `name`), the more of these warnings appear.

`rsfx` does not check code generated by `#[derive(...)]`. The body of a `macro_rules!` counts as code of the module that defines it. `rsfx` checks it where a function body or a contract invokes the macro, with the types of the arguments there. A rule of the macro that no such invocation uses is checked where it is written, without types, so a field with the name of a sealed one gives the warning `W0405` there. The same applies to all the rules of a macro that is also invoked among the items of a module, in a type, a discriminant or a signature, or in an invocation that `rsfx` [cannot expand, or of which it is not certain which macro it invokes](../effects/#macro-expansion).

## Rules for the functions of a module

Three more attributes apply to every function and method of a module and of its nested modules. To exempt a function, add an opt-out attribute that states the reason:

{{< file-example "strict_rules.rsfx" >}}

| Rule | What `rsfx check` rejects | Opt-out |
|---|---|---|
| `#[require_contracts]` | a public function without a non-vacuous `requires` or `ensures` (`E0403`). An `extern "C"` function cannot have one, so it needs the opt-out | `#[no_contract = "<reason>"]` |
| `#[no_swallow]` | code that silently discards the error of a `Result` (`E0408`) | `#[allow_swallow = "<reason>"]` |
| `#[no_wildcard_match]` | a catch-all arm that hides variants of an enum of the program (`E0410`) | `#[allow_wildcard_match = "<reason>"]` |

`#[no_swallow]` and `#[no_wildcard_match]` may also be placed on a single function or method. An opt-out without a reason is an error (`E0407`, `E0409`, `E0411`), and an unnecessary opt-out gives a warning (`W0402`, `W0403`, `W0404`), so that stale opt-outs do not remain. An opt-out does not work on a function that a macro generates: write the function outside the macro.

[Contracts & Testing](../contracts-and-testing/#vacuous-contracts) defines which contracts are vacuous.

### Swallowed errors (`#[no_swallow]`)

On a `Result`, these are rejected: `.ok()`, `.unwrap_or(..)`, `.unwrap_or_default()`, `.unwrap_or_else(..)`, `let _ = ..`, a `match` with an arm that ignores the error (`Err(_) => 0`), and an `if let Ok(..) = ..` without an `else`. Propagate the error with `?`, or handle it in `Err(e) => ..`. The same operations on an `Option` are allowed.

### Catch-all arms (`#[no_wildcard_match]`)

Rust requires a `match` to cover every variant of an enum, unless it has a `_ => ..` arm: a variant added later then silently falls into that arm. The error names the variants that the arm hides; list them explicitly. This applies to enums of the program, including one declared in a function body, not to enums of other crates. An arm with a guard, a `_` in part of a pattern (`(Token::Ident, _)`), `if let`, and `matches!` are allowed.

## Allocation-free hot paths (`#[no_alloc]`)

Mark performance-critical modules or functions with `#[no_alloc]` to reject heap allocations statically:

{{< file-example "sim_hotpath.rsfx" >}}

A call of a function that allocates is also rejected, however deep in the call chain the allocation is, and the error shows the call chain:

```text
error[E0404] main.rsfx:2: function `a` is marked `#[no_alloc]` and cannot call `super::slow`, which allocates: `slow` -> `vec!` (main.rsfx:3)
```

Cloning a value whose type derives `Clone` counts as an allocation if cloning one of its fields allocates, also for a type declared in a function body.

If the type of the value is known, it does not matter how its clone is written: `x.clone()`, `Clone::clone(&x)` and `items.map(Clone::clone)` are the same. There are three exceptions. `Clone::clone(&boxed)` of a `Box` does not count where nothing tells that the result is a `Box`, since it may clone what the `Box` holds. `x.clone()` on a `&&T` counts as a clone of the `T`, although it copies the reference. And for a type of another crate that has the name of one of the standard library, such as another `Vec`, only `x.clone()` counts as an allocation.

A method that a type of a module has from a trait of the program, or through `Deref`, is followed if it is certain which function is called. It is not, for example, where a `use` brings a trait of another crate into scope, where the type derives a trait of another crate, where an `impl` for it calls a macro of another crate among its functions, or where what a `Deref` leads to is a `dyn Trait`. In such a method, a call on `Self` or on a type parameter, such as `self.area()` in a default method, is not followed: which type it is for is not looked at. Nor does `rsfx` find a method that an `impl<T> Trait for T` of the program gives to a type of the standard library, or a default method of a supertrait of a bound.

`rsfx` does not analyze the handler behind an effect, a closure passed as an argument, or an operator, and for other crates it recognizes only the common names of allocating functions.
