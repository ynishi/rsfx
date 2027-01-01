---
title: Diagnostics
weight: 10
---

`rsfx` reports each diagnostic on one line, with the file and line of the `.rsfx` source:

```text
error[E0101] main.rsfx:1: function `a` calls macro `println` requiring effect `Console`, which is neither declared in `with { ... }` nor provided by `using Console = ...`
warning[W0401] main.rsfx:4: vacuous `ensures` contract on function `b`: it is always `true`
```

An `E` is an error, and the command fails. A `W` is a warning: `rsfx check` still ends with `OK` and the exit code 0. An error is downgraded to a warning when it occurs only on a target that the program is probably not meant for; see [Platforms & Features](../platforms-and-features/). `--json` outputs the same information as data, with `severity`, `code`, `message`, `file` and `line`.

The message suggests a fix wherever `rsfx` can. The tables below describe each code.

## Codes from `rustc` and Verus

A `rustc` error in the generated Rust is also reported at your `.rsfx` line, with the `rustc` code: `E0382` is a use of a moved value, and `rustc --explain E0382` gives details. `RUSTC` marks an error for which `rustc` gives no code, and `VERUS` marks an error from Verus.

A few numbers are used by both `rsfx` and `rustc`. A code from the tables below has the meaning given here when the message is about effects, linear values, contracts, or modules.

## Parsing

| Code | What is wrong | Fix |
|---|---|---|
| `E0001` | `rsfx` cannot parse this code, so it cannot check it. | Fix the syntax. |

## Effects

See [Effects & Capabilities](../effects/).

| Code | What is wrong | Fix |
|---|---|---|
| `E0101` | A function uses an effect that it does not declare. | Add it to the `with { .. }`, or handle it with `using`. |
| `E0102` | `STM` is declared together with an external I/O effect. | Move one of the two into a separate function. |
| `E0103` | A name does not resolve to an effect or alias, or is ambiguous; an alias has a modifier; or a `#[mock(..)]` cannot be parsed. | Declare the effect, write the path of the alias, or move the modifier into the alias. |
| `E0104` | An effect is needed as `mut`, but is declared without `mut`. | Write `mut` in the `with { .. }`. |
| `E0105` | `rsfx` cannot resolve which function is called, or no single generated Rust is valid for every `#[cfg(..)]` configuration. | Qualify the call with the module, or write the function once for each configuration. |
| `E0106` | A `using` names no `#[effect]` trait or struct. | Name a declared one. |
| `E0107` | A call needs a capability that `rsfx` cannot pass to it, because the code is in the rules of a macro or the macro uses an argument in different ways; or code that `rsfx` has to check is inside an `include!` or a macro call that it cannot check. | Write the call outside of the macro, bind the value with `let` first, or make the file a `mod`. |
| `E0108` | A `with \|..\|` closure is not passed directly to a function with effects. | Write the closure at the call. |
| `E0109` | The `with` clause of a method does not match its trait. | Make the trait an `#[effect]`, or declare the same effects in both. |
| `E0110` | One capability would be borrowed twice at once, one of the borrows mutable. | Make the two uses one after the other. |
| `E0111` | The type parameter of an effect cannot be resolved, or gets only some of the effects it needs. | Bound it by the `#[effect] trait`, and give it all the effects it needs. |
| `E0112` | An `#[effect]` struct cannot be a capability: it has no port field, or has type parameters. | Give it a field that holds a `&dyn` of an `#[effect] trait`. |
| `E0113` | An `ensures` or `covers` cannot be checked: a function returns a mutable reference, and is a method in a trait `impl`, or uses `old(..)` and destructures a parameter in its signature. | Put the contract on a method of the type's inherent `impl`, or bind the argument to a plain name. |
| `E0114` | Two different `#[effect]` declarations have the same name. | Rename one of them. |
| `E0115` | No configuration of the `#[cfg(..)]` predicates was found that yields a program. | Fix the duplicate definition, or the `compile_error!`. |

## Linear values and blocking

See [Linear Resources & Protocols](../linear-and-protocols/) and [Proof Tokens](../proof-tokens/).

| Code | What is wrong | Fix |
|---|---|---|
| `E0201` | A `#[linear]` value is not consumed. | Pass it to a function that takes ownership of it, or destructure it. |
| `E0202` | A `#[linear]` struct implements `Clone` or `Copy`. | Remove the `derive` or the `impl`. |
| `E0203` | A `#[linear]` value is held across an `.await`. | Consume it before the `.await`. |
| `E0204` | `async` code does blocking work. | Pass the work to a handler that runs it elsewhere. |
| `E0205` | A `#[linear(ghost)]` struct is not zero-sized, or implements `Drop`. | Remove the field or the `impl Drop`, or make it a plain `#[linear]`. |
| `E0206` | A `#[linear]` value is used again after a pattern destructured it. | Read the field with `token.id`, and keep the value. |

## Grades and states

See [Linear Resources & Protocols](../linear-and-protocols/).

| Code | What is wrong | Fix |
|---|---|---|
| `E0301` | The number of uses of an effect does not match its grade. | Fix the calls, or the grade. |
| `E0302` | An indexed effect is not in the required state. | Fix the order of the calls, or the states in the `with { .. }`. |

## Rules of a module or a function

See [Module Rules](../module-rules/) and [Contracts & Testing](../contracts-and-testing/).

| Code | What is wrong | Fix |
|---|---|---|
| `E0401` | A function declares an effect that the `#[allow_effects(..)]` of its module does not allow. | Move the function, or allow the effect. |
| `E0402` | A module is used that `#[deps(..)]` does not list. | Go through a listed module, or list this one. |
| `E0403` | A public function under `#[require_contracts]` has no non-vacuous contract. | Write one, or give a reason with `#[no_contract = ".."]`, as for an `extern "C"` function, which cannot have a contract. |
| `E0404` | A `#[no_alloc]` function allocates, calls a function that does, or declares `Alloc`. | Take what it needs as an argument. |
| `E0405` | A type that a module `#[owns(..)]` is constructed outside of that module. | Call a function of that module. |
| `E0406` | The `#[owns(..)]` declarations form a cycle, or do not have exactly one root. | Name one root and the types it contains. |
| `E0407` | A `#[no_contract]` cannot be parsed, or gives no reason. | Write `#[no_contract = "<reason>"]`. |
| `E0408` | An error is silently discarded under `#[no_swallow]`. | Propagate it with `?`, or handle it. |
| `E0409` | An `#[allow_swallow]` cannot be parsed, or gives no reason. | Write `#[allow_swallow = "<reason>"]`. |
| `E0410` | A catch-all arm hides variants under `#[no_wildcard_match]`. | List the variants explicitly. |
| `E0411` | An `#[allow_wildcard_match]` cannot be parsed, or gives no reason. | Write `#[allow_wildcard_match = "<reason>"]`. |
| `E0412` | A sealed field is used outside of its module. | Call a function of that module. |
| `E0413` | A `#[seal_fields(..)]` cannot be parsed, names no field or a field that another module seals, or is not on a `mod`. | Name a field of a struct of the program, in one module only. |
| `E0414` | An `old(..)` is where there is no value from before the call. | See [`old`](../contracts-and-testing/#the-value-before-the-call-old). |
| `E0415` | A `#[generator]` cannot be used. | Write a function of a module that has no effects and is not generic, one for each type of the program. |

## Warnings

| Code | What is wrong | Fix |
|---|---|---|
| `W0401` | A contract is vacuous. | Refer to an argument or to `result`, or remove it. |
| `W0402` | A `#[no_contract]` is not needed. | Remove it. |
| `W0403` | An `#[allow_swallow]` is not needed. | Remove it. |
| `W0404` | An `#[allow_wildcard_match]` is not needed. | Remove it. |
| `W0405` | A field has the same name as a sealed field, and the type it belongs to is unknown. | Annotate the type: `let x: Type = ..`. |
| `W0406` | Code is not part of the program in any configuration that was found. | Fix its `#[cfg(..)]`, or remove the code. |
| `W0407` | A `#[linear(ghost)]` struct can be constructed outside of its module, so it proves nothing. | Give it a private field. |
| `W0408` | A call of a macro of the program is not expanded, so what it generates is not checked. | Write out what it generates, or simplify the macro. |
