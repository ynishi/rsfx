---
title: Proof Tokens
weight: 4
---

Some steps must happen in a fixed order: check before you lower, authenticate before you send, report the warnings before you finish. A comment can ask for that order. A value that only the first step returns, and that the second step takes as a parameter, makes the compiler enforce it. `#[linear(ghost)]` marks such a value, and it has no run-time cost.

{{< file-example "proof_pipeline.rsfx" >}}

There are two kinds of proof here:

- **`Checked` is a permission.** `lower` takes one, and only `check` returns one, so nothing is lowered without being checked.
- **`Unreported` is an obligation.** `main` receives one and must pass it to `flush`. If that call is omitted, `rsfx check` reports `E0201`: `found` is not consumed.

Each is consumed exactly once, like any `#[linear]` value. A second use of `checked` is rejected, so one check cannot vouch for two source texts.

## How to write one

1. Put the struct in the module that performs the step, with a private field: `pub struct Checked(());`.
2. Mark it `#[linear(ghost)]`.
3. Return it from the function that performs the step, and take it as a parameter in the function that requires the step.
4. Give it a method that consumes it (`let Checked(()) = self;`).

## The rules

`#[linear(ghost)]` marks a zero-sized linear struct: a proof that a step was taken, or that an obligation is still open. It is consumed once, like any `#[linear]` value, and `rsfx check` reports (`E0205`) a field that holds run-time data, or an `impl Drop`. Its fields may be `()`, `PhantomData<..>`, and other `#[linear(ghost)]` structs.

A private field, as in `pub struct Checked(());`, prevents other modules from constructing the proof themselves. `rsfx check` warns (`W0407`) about a `#[linear(ghost)]` struct that can be constructed outside its module. If any code may create one, as with a marker for an open obligation, give it a private field and a `pub fn` that constructs it. Every module of a crate can access the private fields of a struct at the crate root, so `rsfx` does not warn there.

With `#[linear(ghost, or_error)]`, it may be dropped where the function returns early with an error.

A proof can be specific to a type: `struct Held<T>(PhantomData<T>)` is a distinct type for each `T`, so a proof for one `T` cannot be used as a proof for another.

| Code | What is wrong |
|---|---|
| `E0201` | A proof is not consumed. |
| `E0202` | It implements `Clone` or `Copy`, and could be used twice. |
| `E0205` | It holds run-time data, or has an `impl Drop`. |
| `W0407` | It can be constructed outside its module, so it proves nothing. |

For values that hold run-time data, such as a connection or a reservation, see [Linear Resources & Protocols](../linear-and-protocols/).
