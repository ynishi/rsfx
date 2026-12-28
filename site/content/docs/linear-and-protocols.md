---
title: Linear Resources & Protocols
weight: 3
---

Rust's affine type system prevents double-use, while `#[linear]` in `rsfx` also prevents silently dropping a value without consuming it.

Taking a `#[linear]` struct apart (`let Token { id } = token;`) consumes it, too: `token` cannot be used after that, also where Rust alone would only copy what is bound. To read a field and keep the value, write `token.id`.

## 1-to-1 linear consumption, grades, and state transitions

Linear values must be consumed along every control-flow path, including `if`/`match` branches and `?` early returns. Combined with graded effects (`Audit[1]`) and indexed state transitions (`Conn(Disconnected -> Authenticated)`), protocols are checked statically:

{{< file-example "protocol.rsfx" >}}

## Domain boundaries with phantom states

Linear tokens pair naturally with Rust newtypes and phantom state types:

{{< file-example "order_domain.rsfx" >}}

## Structured concurrency and `.await` safety

`rsfx` prevents holding `#[linear]` values (such as lock guards or `JoinHandle` tokens) across `.await` points and rejects `Blocking` effects inside `async` contexts:

{{< file-example "async_safety.rsfx" >}}
