---
title: Proof Tokens
weight: 4
---

Some steps have to come in an order: check before you lower, authenticate before you send, tell of the warnings before you end. A comment can ask for it. A value that only the first step gives, and that the second one takes, makes the compiler ask for it. `#[linear(ghost)]` marks such a value, and it costs nothing when the program runs.

{{< file-example "proof_pipeline.rsfx" >}}

There are two kinds of proof here:

- **`Checked` lets something be done.** `lower` takes one, and only `check` gives one, so nothing is lowered that was not checked.
- **`Unreported` asks for something to be done.** `main` got one, and has to give it to `flush`. If that call is left out, `rsfx check` says `E0201`: `found` is not consumed.

Each is used once, as any `#[linear]` value. A second use of `checked` is refused, so one check does not stand for two texts.

## How to write one

1. Put the struct into the module that does the step, with a private field: `pub struct Checked(());`.
2. Mark it `#[linear(ghost)]`.
3. Let the function that does the step return it, and the function that needs the step take it.
4. Give it a method that uses it up (`let Checked(()) = self;`).

## The rules

`#[linear(ghost)]` marks a linear struct that holds nothing at run time: the proof that a step was taken, or that something is still to be done. It is consumed once, as any `#[linear]` value, and `rsfx check` reports (`E0205`) a field that is something at run time, or an `impl Drop`. It may hold `()`, `PhantomData<..>` and other `#[linear(ghost)]` structs.

A private field, as in `pub struct Checked(());`, keeps other modules from making the proof themselves. `rsfx check` warns (`W0407`) of a `#[linear(ghost)]` struct that can be made outside of its module. Where anyone may make one, as of a mark that something is still to be done, give it a private field and a `pub fn` that makes it. A struct at the root of a crate is seen by every module of it, with its private fields, so nothing is said there.

With `#[linear(ghost, or_error)]`, it may be dropped where the function leaves by an error.

A proof can be of something: `struct Held<T>(PhantomData<T>)` is another type for each `T`, so that a proof for one is not taken for another.

| Code | What is wrong |
|---|---|
| `E0201` | A proof is not used up. |
| `E0202` | It has `Clone` or `Copy`, and could be used twice. |
| `E0205` | It holds something at run time, or has an `impl Drop`. |
| `W0407` | It can be made outside of its module, and proves nothing then. |

For values that do hold something, such as a connection or a reservation, see [Linear Resources & Protocols](../linear-and-protocols/).
