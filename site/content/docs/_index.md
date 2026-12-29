---
title: Documentation
weight: 1
---

Welcome to the **rsfx** guide. Use these pages to learn the language concepts and workflow. `rsfx --help` lists the commands and their options.

**Begin here**

- [Getting Started](getting-started): install `rsfx`, and run your first program.

**What a function says of itself**

- [Effects & Capabilities](effects): `#[effect]`, `with`, `using`, aliases, and closures.
- [Linear Resources & Protocols](linear-and-protocols): `#[linear]`, how often and in which order effects are used, and async safety.
- [Proof Tokens](proof-tokens): `#[linear(ghost)]`, for steps that have to come in an order.

**What holds for a module**

- [Module Rules](module-rules): layers, ownership, sealed fields, errors that are not dropped, and code that does not allocate.

**Is it right?**

- [Contracts & Testing](contracts-and-testing): `requires`, `ensures`, `old(..)`, `covers`, `rsfx test`, and `#[mock]`.
- [Verification with Verus](verification): proofs for all inputs, and what is not covered.

**In a real project**

- [Platforms & Features](platforms-and-features): code under `#[cfg(..)]`.
- [External Crates](external-crates): the dependencies of a `Cargo.toml`.
- [Diagnostics](diagnostics): what each code means, and how to mend it.
