---
title: Linear Resources & Protocols
weight: 3
---

Rust's affine type system prevents double-use, while `#[linear]` in `rsfx` also prevents silently dropping a value without consuming it.

Taking a `#[linear]` struct apart (`let Token { id } = token;`) consumes it, too: `token` cannot be used after that, also where Rust alone would only copy what is bound. To read a field and keep the value, write `token.id`.

One second use is not refused yet: of a value that a pattern may leave where it is, such as in a `match` with a `_` arm, or of one that is taken apart inside of a tuple or an `Option` (`Some(Token { id })`).

## 1-to-1 linear consumption, grades, and state transitions

Linear values must be consumed along every control-flow path, including `if`/`match` branches and `?` early returns. Combined with graded effects (`Audit[1]`) and indexed state transitions (`Conn(Disconnected -> Authenticated)`), protocols are checked statically:

{{< file-example "protocol.rsfx" >}}

## Domain boundaries with phantom states

Linear tokens pair naturally with Rust newtypes and phantom state types:

{{< file-example "order_domain.rsfx" >}}

A `#[linear]` struct has no `Clone` and no `Copy`, by `derive` or by hand (`E0202`). `rsfx` does not see a method of your own that makes a second value. Give the struct a private field, as in `pub struct Proof(());`, and only its own module, and those inside of it, can make one.

## Proof tokens that cost nothing

`#[linear(ghost)]` marks a linear struct that holds nothing at run time: the proof that a step was taken, or that something is still to be done. It is consumed once, as any `#[linear]` value, and `rsfx check` reports (`E0205`) a field that is something at run time, or an `impl Drop`. It may hold `()`, `PhantomData<..>` and other `#[linear(ghost)]` structs.

A private field, as in `pub struct Checked(());`, keeps other modules from making the proof themselves. With `#[linear(ghost, or_error)]`, it may be dropped where the function leaves by an error.

{{< file-example "proof_pipeline.rsfx" >}}

## Structured concurrency and `.await` safety

`rsfx` prevents holding `#[linear]` values (such as lock guards or `JoinHandle` tokens) across `.await` points and rejects `Blocking` effects inside `async` contexts:

{{< file-example "async_safety.rsfx" >}}
