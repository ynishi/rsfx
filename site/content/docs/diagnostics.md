---
title: Diagnostics
weight: 10
---

`rsfx` says what is wrong in one line, with the file and line of the `.rsfx` source:

```text
error[E0101] main.rsfx:1: function `a` calls macro `println` requiring effect `Console`, which is neither declared in `with { ... }` nor provided by `using Console = ...`
warning[W0401] main.rsfx:4: vacuous `ensures` contract on function `b`: it is always `true`
```

An `E` is an error, and the command fails. A `W` is a warning: `rsfx check` still ends with `OK` and the exit code 0. An error may be turned down to a warning where it holds only on a target for which the program is likely not meant; see [Platforms & Features](../platforms-and-features/). `--json` gives the same as data, with `severity`, `code`, `message`, `file` and `line`.

The message says how to mend it wherever `rsfx` can tell. The tables here say what each code is about.

## Whose code is it?

What `rustc` finds in the generated Rust is said at your line, too, with the code of `rustc`: `E0382` is a value that is used after it was moved, and `rustc --explain E0382` tells more. `RUSTC` stands for an error to which `rustc` gives no code, and `VERUS` for one of Verus.

A few numbers belong to both. In `rsfx`, a code from the tables below has the meaning given here where the message speaks of effects, linear values, contracts or modules.

## Reading the program

| Code | What is wrong | How to mend it |
|---|---|---|
| `E0001` | `rsfx` cannot read this code, so it cannot check it. | Mend the syntax. |

## Effects

See [Effects & Capabilities](../effects/).

| Code | What is wrong | How to mend it |
|---|---|---|
| `E0101` | A function uses an effect that it does not declare. | Add it to the `with { .. }`, or handle it with `using`. |
| `E0102` | `STM` stands beside an effect that reaches outside of the program. | Do the one or the other in a function of its own. |
| `E0103` | A name stands for no effect or alias, or for more than one; an alias has a mark; or a `#[mock(..)]` cannot be read. | Declare the effect, write the path of the alias, or put the mark into the alias. |
| `E0104` | An effect is needed as `mut`, and is there without it. | Write `mut` in the `with { .. }`. |
| `E0105` | `rsfx` cannot tell which function is called, or no one text of Rust fits every `#[cfg(..)]`. | Name the module at the call, or write the function once for each case. |
| `E0106` | A `using` names no `#[effect]` trait or struct. | Name one that is declared. |
| `E0107` | Something that `rsfx` follows stands in a macro or an `include!`, where it cannot. | Bind the value with `let` first, or make the file a `mod`. |
| `E0108` | A `with \|..\|` closure is not given straight to a function with effects. | Write the closure at the call. |
| `E0109` | The `with` of a method does not go with its trait. | Make the trait an `#[effect]`, or declare the same effects in both. |
| `E0110` | One capability would be lent twice, once of them as `mut`. | Do the two one after the other. |
| `E0111` | A type parameter that stands for an effect cannot be made out, or is given too little. | Bound it by the `#[effect] trait`, and give it all it needs. |
| `E0112` | An `#[effect] struct` cannot be a capability: it holds no port, or has type parameters. | Let it hold a `&dyn` of an `#[effect] trait`. |
| `E0113` | An `ensures` or a `covers` cannot be held to, as the function lends something to be changed. | Put the contract at a method of the type's own `impl`, or take the argument by a name. |
| `E0114` | Two `#[effect]`s have one name. | Give one of them another. |
| `E0115` | The `#[cfg(..)]`s leave no program on any target. | Mend the name that is there twice, or the `compile_error!`. |

## Linear values and blocking

See [Linear Resources & Protocols](../linear-and-protocols/) and [Proof Tokens](../proof-tokens/).

| Code | What is wrong | How to mend it |
|---|---|---|
| `E0201` | A `#[linear]` value is not used up on every way through the function. | Give it to a function that takes it, or take it apart. |
| `E0202` | A `#[linear]` struct has `Clone` or `Copy`. | Take the `derive` or the `impl` out. |
| `E0203` | A `#[linear]` value is held across an `.await`. | Use it up before. |
| `E0204` | Blocking work is done in `async` code. | Hand it to a handler that does it elsewhere. |
| `E0205` | A `#[linear(ghost)]` struct is something at run time. | Take out the field or the `impl Drop`, or make it a plain `#[linear]`. |
| `E0206` | A `#[linear]` value is used again after a pattern took it apart. | Read a field with `token.id`, and keep the value. |

## Grades and states

See [Linear Resources & Protocols](../linear-and-protocols/).

| Code | What is wrong | How to mend it |
|---|---|---|
| `E0301` | An effect is used more or less often than its grade (`Store[1]`) says. | Mend the calls, or the grade. |
| `E0302` | An effect is not in the state it has to be in. | Mend the order of the calls, or the states in the `with { .. }`. |

## Rules of a module or a function

See [Module Rules](../module-rules/) and [Contracts & Testing](../contracts-and-testing/).

| Code | What is wrong | How to mend it |
|---|---|---|
| `E0401` | An effect is above the `#[allow_effects(..)]` of the module. | Move the function, or allow the effect. |
| `E0402` | A module is used that `#[deps(..)]` does not list. | Go through one that is listed, or list it. |
| `E0403` | A public function under `#[require_contracts]` has no contract that says something. | Write one, or give a reason with `#[no_contract = ".."]`. |
| `E0404` | A `#[no_alloc]` function allocates, or calls one that does. | Take what it needs as an argument. |
| `E0405` | A type that a module `#[owns(..)]` is made outside of it. | Call a function of that module. |
| `E0406` | The types of an `#[owns(..)]` have no single root, or go in a circle. | Name one root and what it holds. |
| `E0407` | A `#[no_contract]` cannot be read, or gives no reason. | Write `#[no_contract = "<reason>"]`. |
| `E0408` | An error is dropped without a word under `#[no_swallow]`. | Hand it on with `?`, or handle it. |
| `E0409` | An `#[allow_swallow]` cannot be read, or gives no reason. | Write `#[allow_swallow = "<reason>"]`. |
| `E0410` | A catch-all arm hides variants under `#[no_wildcard_match]`. | Write the variants out. |
| `E0411` | An `#[allow_wildcard_match]` cannot be read, or gives no reason. | Write `#[allow_wildcard_match = "<reason>"]`. |
| `E0412` | A sealed field is used outside of its module. | Ask that module: call a function of it. |
| `E0413` | A `#[seal_fields(..)]` cannot be read, names no field or one that another module seals, or stands at no module. | Name a field of a struct of the program, in one module alone. |
| `E0414` | An `old(..)` stands where there is no value from before the call. | See [`old`](../contracts-and-testing/#the-value-before-the-call-old). |

## Warnings

| Code | What it says | How to mend it |
|---|---|---|
| `W0401` | A contract says nothing. | Let it speak of an argument or of `result`, or take it out. |
| `W0402` | A `#[no_contract]` is not needed. | Take it out. |
| `W0403` | An `#[allow_swallow]` is not needed. | Take it out. |
| `W0404` | An `#[allow_wildcard_match]` is not needed. | Take it out. |
| `W0405` | A field has the name of a sealed one, and `rsfx` cannot tell whose it is. | Write the type: `let x: Type = ..`. |
| `W0406` | Code is in no program on any target. | Mend its `#[cfg(..)]`, or take the code out. |
| `W0407` | A `#[linear(ghost)]` struct can be made outside of its module, and proves nothing then. | Give it a private field. |
