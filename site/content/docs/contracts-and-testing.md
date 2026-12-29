---
title: Contracts & Testing
weight: 6
aliases:
  - /docs/contracts-and-verification/
---

A contract says what a function asks of its caller, and what it promises. It stands in the head of the function, is checked when the program runs, and tells `rsfx test` what to try.

```rust
fn half_up(n: u64) -> u64
    requires n < 1_000
    ensures result * 2 >= n
{
    (n + 1) / 2
}
```

| Clause | Who has to see to it | Where it is looked at |
|---|---|---|
| `requires <expr>` | the caller | at the start of each call, also in release builds |
| `ensures <expr>` | the function; `result` is what it gives back | behind the body, in debug builds and in `rsfx test` |
| `covers <expr>` | the tests | in `rsfx test` alone |

An expression is plain Rust over the arguments and `result`, with one word more: [`old(...)`](#the-value-before-the-call-old). A clause may stand more than once, and a comma parts several expressions. An argument that is given by value and named in an `ensures` is seen as it was before the call, and has to be `Clone` for that.

To prove a contract for all inputs, and not only try it, see [Verification with Verus](../verification/).

## Contracts that say nothing

`ensures true` is no contract. `rsfx check` warns (`W0401`) of a clause that is always `true`, of `requires false`, and of one that speaks of no argument, `self`, `const` generic, or `result`. Such a clause does not satisfy `#[require_contracts]`.

## The value before the call (`old`)

Of a `&mut` argument, and of a field of `&mut self`, an `ensures` sees what the body left there. `old(<expr>)` is the value `<expr>` had when the function was entered:

{{< file-example "old_values.rsfx" >}}

`<expr>` is evaluated once, after the `requires` held and before the body runs, and only where the `ensures` is checked: in debug builds and in `rsfx test`. It may stand in a `covers` as well.

Only the value of `<expr>` is kept, so an argument that `old(...)` alone speaks of needs no `Clone`. Write what can be kept:

- `old(n)` of an `n: &mut T`, or `old(whole)` of a value that is not `Copy`, takes away what the body needs, and rustc refuses it (`E0382`). Write `old(*n)`, `old(whole.len())`, or `old(whole.clone())`.
- It is evaluated each time the function is entered, whatever stands beside it. `v.is_empty() || old(v[0]) == 1` panics when `v` is empty: write `old(v.first().copied())`.

`E0414` reports an `old(...)` that stands for no such value:

- in a `requires`, which is looked at before the call anyway;
- around `result`, or around another `old(...)`;
- around no expression, or more than one;
- around a name that the same contract binds outside of it (`Some(n) if n == old(n)`): give it another name there;
- in a macro whose arguments `rsfx` cannot read.

A function, a tuple struct, a variant, a `const`, a `static`, or an argument of the program that is named `old` keeps its meaning, as does what a `use` names so, and then there is no `old(...)` of `rsfx` in that place. `rsfx` does not see an `old` that only a `use krate::*;` brings from another crate, or that a macro makes which it cannot expand, such as one of another crate.

A function that takes an argument apart in its head (`(a, b): (u32, u32)`) runs its body in a closure when it has an `old(...)`. A closure cannot give back what it borrows from an argument: `E0113` says so of a `&mut`, and rustc of the rest (`captured variable cannot escape`). Take the argument by a name there.

Verus gets the same meaning: `old(v.len())` is handed to it as `(old(v).len())`, and a `&mut` argument outside of an `old(...)` as `final(v)`. An argument that holds a `&mut` inside of its type (`Option<&mut T>`) has no such form: a function with an `old(...)` of one is `NOT COVERED`.

## Deterministic property-based testing (`rsfx test`)

`rsfx test` runs `#[property]` functions with seeded deterministic generators, automatic shrinking, branch reachability reporting, `#[mock(Effect)]` test handlers, and automatic testing of `ensures` clauses:

{{< file-example "pbt_chemistry.rsfx" >}}

Run it with:

```sh
rsfx test examples/pbt_chemistry.rsfx
```

The inputs are the same each time, 1000 for each function. A number that stands in the code (`cases = 200`, `seed = 42`) or on the command line (`--cases`, `--seed`) changes that, and `--only <text>` tries only what has the text in its name.

A `#[property]` holds when it returns `true`, or runs through when it returns nothing. Let it return an `Option<bool>` to say nothing of some inputs (`None`). Values of the types of the program are made as other code would make them: by their functions, or by their fields where these can be seen.

## What `rsfx test` says

| Word | What it means |
|---|---|
| `PASS` | It held in every case. |
| `SMOKE` | It ran without a panic, but nothing in it could have failed. |
| `FAILED` | It did not hold. The smallest inputs found for that follow, and the seed. |
| `UNCOVERED` | No case that passed met a `covers`. |
| `NOT TESTED` | No input met the `requires`. |
| `SKIPPED` | It cannot be tried, and why: it is `async`, is a method of a trait, or has an effect without a mock. |

`FAILED`, `UNCOVERED` and `NOT TESTED` make the command fail, and so does a run in which nothing could be tried. A counterexample is Rust that you can read:

```text
FAILED wrong (seed=17911839290282890590, minimal counterexample: n=30): rsfx ensures failed: result < 10
```

`SMOKE` is counted apart from `PASS`. To make a `PASS` of it, give the function an `ensures`, let the `#[property]` return a `bool`, or write an `assert!` in it.

`rsfx test` runs on the machine it is called on: it tries what the `#[cfg(...)]`s leave there, with the features that `cargo` would switch on, and says `SKIPPED` of the rest.

## Did it try what matters? (`covers`)

A test may pass though every input took the same way, such as a parser that refused them all. `covers <expr>`, written beside `requires` and `ensures`, names a condition that at least one passing case has to meet (`covers result.is_ok()`); when none does, `rsfx test` says `UNCOVERED` and fails. It is a plain Rust expression over the arguments and `result`, in which `old(...)` may stand, too. It is no promise to callers: it is left out of `emit-rust`, `build`, `run`, and Verus, and does not satisfy `#[require_contracts]`.

Of a `#[property]`, `rsfx test` also says by itself which code no case came to (`no case came to line 4`), without failing. A branch that only gives an answer (`return false`, `None`) is not counted.

## Effects in a test (`#[mock]`)

A function with effects needs a handler for each of them. `#[mock(Effect)]` marks a type that is one. `rsfx test` makes values of it as of any other type, so the function is tried on many states, and a counterexample tells the state with the arguments:

{{< file-example "mocked_store.rsfx" >}}

With a `withdraw` that empties the account before it looks at the amount, the property fails:

```text
FAILED bank::an_error_takes_nothing (seed=15335595408977774596, minimal counterexample: from="", amount=2, Accounts=Memory::open(Memory::new(), "", 1)): property returned false
```

One type may stand for several effects (`#[mock(Read, Store)]`). A mock that is for tests alone goes into a `#[cfg(test)]` module. Without a mock, a function is `SKIPPED`, and a `#[property]` is an error. Two effects need none: a `Clock` with `fn now(&self) -> u64` alone, and a `Draw` with `fn next_u64(&mut self) -> u64` alone.
