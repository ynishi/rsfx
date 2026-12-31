---
title: Documentation
description: The guide to rsfx, its language concepts and its workflow.
weight: 1
---

Welcome to the **rsfx** guide. Use these pages to learn the language concepts and workflow. `rsfx --help` lists the commands and their options.

**Begin here**

- [Getting Started](getting-started): install `rsfx`, and run your first program.
- [Changelog](https://github.com/ynishi/rsfx/blob/main/CHANGELOG.md): new features, and the changes to make when you upgrade.

**Function signatures**

- [Effects & Capabilities](effects): `#[effect]`, `with`, `using`, aliases, and closures.
- [Linear Resources & Protocols](linear-and-protocols): `#[linear]`, how often and in which order effects are used, and async safety.
- [Proof Tokens](proof-tokens): `#[linear(ghost)]`, for steps that must happen in a fixed order.

**Module rules**

- [Module Rules](module-rules): layers, ownership, sealed fields, swallowed errors, and allocation-free code.

**Testing and verification**

- [Contracts & Testing](contracts-and-testing): `requires`, `ensures`, `old(..)`, `covers`, `rsfx test`, `#[generator]`, `rsfx mutate`, and `#[mock]`.
- [Verification with Verus](verification): proofs for all inputs, and the code Verus does not cover.

**In a real project**

- [Platforms & Features](platforms-and-features): code under `#[cfg(..)]`.
- [External Crates](external-crates): the dependencies of a `Cargo.toml`.
- [Diagnostics](diagnostics): what each code means, and how to fix it.
