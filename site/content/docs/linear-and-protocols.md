---
title: Linear Resources & Protocols
weight: 3
---

Rust's affine type system prevents double-use, while `#[linear]` in `rsfx` also prevents silently dropping a value without consuming it.

Taking a `#[linear]` struct apart (`let Token { id } = token;`) consumes it, too: `token` cannot be used after that, also where Rust alone would only copy what is bound. To read a field and keep the value, write `token.id`.

This holds also where the pattern may fail or stands inside of another one, such as in a `match` with a `_` arm, a tuple or an `Option` (`Some(Token { id })`): the value is consumed on the way on which the pattern matched, and is still there on the others.

A second use is not refused yet behind an or-pattern whose cases take the struct apart differently, behind a guard that uses a name of a type `rsfx` does not know or a `ref`, of what is in a type with an `impl Drop` or in a `static`, in the condition of a `while` (also `while let`), in the guard of an arm, and behind a pattern with a `ref mut`.

## 1-to-1 linear consumption, grades, and state transitions

Linear values must be consumed along every control-flow path, including `if`/`match` branches and `?` early returns. Combined with graded effects (`Audit[1]`) and indexed state transitions (`Conn(Disconnected -> Authenticated)`), protocols are checked statically:

{{< file-example "protocol.rsfx" >}}

## Domain boundaries with phantom states

Linear tokens pair naturally with Rust newtypes and phantom state types:

{{< file-example "order_domain.rsfx" >}}

## Proof tokens that cost nothing

`#[linear(ghost)]` marks a linear struct that holds nothing at run time: the proof that a step was taken, or that something is still to be done. It is consumed once, as any `#[linear]` value, and `rsfx check` reports (`E0205`) a field that is something at run time, or an `impl Drop`. It may hold `()`, `PhantomData<..>` and other `#[linear(ghost)]` structs.

A private field, as in `pub struct Checked(());`, keeps other modules from making the proof themselves. With `#[linear(ghost, or_error)]`, it may be dropped where the function leaves by an error.

{{< file-example "proof_pipeline.rsfx" >}}

## Structured concurrency and `.await` safety

`rsfx` prevents holding `#[linear]` values (such as lock guards or `JoinHandle` tokens) across `.await` points and rejects `Blocking` effects inside `async` contexts:

{{< file-example "async_safety.rsfx" >}}
