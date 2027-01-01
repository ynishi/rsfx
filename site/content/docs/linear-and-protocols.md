---
title: Linear Resources & Protocols
weight: 3
---

Rust's affine type system prevents double-use, while `#[linear]` in `rsfx` also prevents silently dropping a value without consuming it.

Destructuring a `#[linear]` struct (`let Token { id } = token;`) also consumes it: `token` cannot be used afterwards, even where plain Rust would only copy the bound fields. To read a field and keep the value, write `token.id`.

This also applies to a refutable or nested pattern, such as in a `match` with a `_` arm, a tuple, or an `Option` (`Some(Token { id })`): the value is consumed on the control-flow path where the pattern matched, and remains available on the other paths.

A closure that destructures a captured linear struct can be called only once (`FnOnce`).

An argument of a `macro_rules!` of the program counts as the macro uses it, because `rsfx` checks the code that the macro generates as if it were written at the call. `m!(token)` consumes `token` only if the macro consumes its argument on every control-flow path. A macro that drops the argument, passes it to `stringify!`, only borrows it (`&$e`, `$n.id`), discards it (`let _ = $e;`, `$e;`), or uses it on some of the paths (`if c { $e }`) leaves the value to be consumed elsewhere (`E0201`). So does one that declares a variable of its own with the same name (`m!(token, token + 1)` with `let $n = 3; $e`). A value that a macro makes, a `return` or a `?` in its rules, and an `.await` in them count as well. The page [Effects & Capabilities](../effects/#macro-expansion) lists the calls whose code `rsfx` does not check in this way: there, an argument counts as it is written at the call.

`rsfx` leaves such a nested pattern unchanged in the generated Rust when it cannot tell that Rust would allow the move and that nothing would be dropped earlier: for example in the condition of a `while let`, behind a `ref mut`, in an assignment (`Token { id: n } = token;`), or where the pattern, or the `let` or the `match` with it, is in the rules of a macro. There `rsfx check` rejects a second use itself (`E0206`), such as in the next iteration of the loop. Binding another part of the value, or `let _ = token;`, is not a use of the destructured struct, and a new value assigned to the variable may be used.

Some patterns only inspect a value: patterns in `matches!(..)`, patterns on an indexed place (`v[0]`), on a `static`, or on data behind a pointer other than a `Box`, and, in a match guard, patterns on a binding of the arm. A value held by a variable is still there afterwards and must still be consumed once. A value in a `static` or behind such a pointer does not belong to the variable, so `rsfx` does not require it to be consumed. In these patterns, bind a field that is not `Copy` with `ref`, or skip it with `..`: a by-value binding in `matches!(..)` moves the field out of the value, and Rust rejects a move out of an indexed place (`E0508`).

`rsfx` does not reject a second use in these cases:

- a place whose type `rsfx` cannot infer, or a path through such a type, because it may be a reference: `rsfx` does not track such a value at all;
- a variable of which a pattern destructures a field (`w.t`) without moving it: `rsfx` tracks the variable as a whole;
- a second call of a closure, when the struct has an `impl Drop` or a field that is not known to be `Copy`, or the pattern has a `ref` (a use of the variable itself after the closure is rejected);
- a parameter of a nested function (one declared inside another function), when its pattern does not move the value;
- a name in arguments that `rsfx` cannot parse, of a macro of another crate or of a call that it cannot expand, because the name may refer to something else there.

## 1-to-1 linear consumption, grades, and state transitions

Linear values must be consumed along every control-flow path, including `if`/`match` branches and `?` early returns. Combined with graded effects (`Audit[1]`) and indexed state transitions (`Conn(Disconnected -> Authenticated)`), protocols are checked statically:

{{< file-example "protocol.rsfx" >}}

## Domain boundaries with phantom states

Linear tokens pair naturally with Rust newtypes and phantom state types:

{{< file-example "order_domain.rsfx" >}}

A `#[linear]` struct must not implement `Clone` or `Copy`, neither by `derive` nor by a hand-written `impl` (`E0202`). `rsfx` does not detect a method of your own that creates a second value. Give the struct a private field, as in `pub struct Proof(());`, so that only its own module and the modules nested in it can construct one.

A zero-sized linear struct, such as a proof that a step was taken, has its own page: [Proof Tokens](../proof-tokens/).

## Structured concurrency and `.await` safety

`rsfx` prevents holding `#[linear]` values (such as lock guards or `JoinHandle` tokens) across `.await` points and rejects `Blocking` effects inside `async` contexts:

{{< file-example "async_safety.rsfx" >}}
