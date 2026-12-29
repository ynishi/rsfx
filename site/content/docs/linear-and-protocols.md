---
title: Linear Resources & Protocols
weight: 3
---

Rust's affine type system prevents double-use, while `#[linear]` in `rsfx` also prevents silently dropping a value without consuming it.

Taking a `#[linear]` struct apart (`let Token { id } = token;`) consumes it, too: `token` cannot be used after that, also where Rust alone would only copy what is bound. To read a field and keep the value, write `token.id`.

This holds also where the pattern may fail or stands inside of another one, such as in a `match` with a `_` arm, a tuple or an `Option` (`Some(Token { id })`): the value is consumed on the way on which the pattern matched, and is still there on the others.

A closure that takes a linear struct of its surroundings apart can be called once only (`FnOnce`).

Such an inner pattern is left as it is where `rsfx` does not know that Rust would allow the move, and that nothing is dropped sooner: in the condition of a `while let`, behind a `ref mut`, or in an assignment (`Token { id: n } = token;`), for example. There `rsfx check` refuses a second use itself (`E0206`), such as in the next round of the loop. To name another part of the value, or `let _ = token;`, is no use of what was taken apart, and a new value may be used again.

Some patterns only look at a value: those of `matches!(..)`, of an indexed place (`v[0]`), of a `static`, of what is behind a pointer other than a `Box`, and, in the guard of an arm, of a name that the arm binds. A value that a variable holds is still in it afterwards, and is to be used once; what is in a `static` or behind such a pointer is not the variable's, and nothing is asked of it. Take a field that is not `Copy` with `ref` or `..` there: a name for it in `matches!(..)` moves it out of the value, and Rust refuses one on an indexed place (`E0508`).

A second use is not refused yet:

- of a place whose type `rsfx` does not know, or that goes through a type it does not know, since that may be a reference: `rsfx` does not follow such a value at all;
- of a variable of which a pattern takes apart a field (`w.t`) without moving it: the variable is followed as a whole;
- in a second call of a closure, where the struct has an `impl Drop` or a field that is not known to be `Copy`, or the pattern a `ref` (a use of the variable itself after the closure is refused);
- of a parameter of a function that is declared inside of another one, where its pattern does not move;
- of a name in the arguments of a macro that `rsfx` cannot read, which may stand for something else there.

## 1-to-1 linear consumption, grades, and state transitions

Linear values must be consumed along every control-flow path, including `if`/`match` branches and `?` early returns. Combined with graded effects (`Audit[1]`) and indexed state transitions (`Conn(Disconnected -> Authenticated)`), protocols are checked statically:

{{< file-example "protocol.rsfx" >}}

## Domain boundaries with phantom states

Linear tokens pair naturally with Rust newtypes and phantom state types:

{{< file-example "order_domain.rsfx" >}}

A `#[linear]` struct has no `Clone` and no `Copy`, by `derive` or by hand (`E0202`). `rsfx` does not see a method of your own that makes a second value. Give the struct a private field, as in `pub struct Proof(());`, and only its own module, and those inside of it, can make one.

## Proof tokens that cost nothing

`#[linear(ghost)]` marks a linear struct that holds nothing at run time: the proof that a step was taken, or that something is still to be done. It is consumed once, as any `#[linear]` value, and `rsfx check` reports (`E0205`) a field that is something at run time, or an `impl Drop`. It may hold `()`, `PhantomData<..>` and other `#[linear(ghost)]` structs.

A private field, as in `pub struct Checked(());`, keeps other modules from making the proof themselves. `rsfx check` warns (`W0407`) of a `#[linear(ghost)]` struct that can be made outside of its module. Where anyone may make one, as of a mark that something is still to be done, give it a private field and a `pub fn` that makes it. A struct at the root of a crate is seen by every module of it, with its private fields, so nothing is said there.

With `#[linear(ghost, or_error)]`, it may be dropped where the function leaves by an error.

{{< file-example "proof_pipeline.rsfx" >}}

## Structured concurrency and `.await` safety

`rsfx` prevents holding `#[linear]` values (such as lock guards or `JoinHandle` tokens) across `.await` points and rejects `Blocking` effects inside `async` contexts:

{{< file-example "async_safety.rsfx" >}}
