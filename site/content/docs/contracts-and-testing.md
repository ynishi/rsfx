---
title: Contracts & Testing
weight: 6
aliases:
  - /docs/contracts-and-verification/
---

A contract states the preconditions and postconditions of a function. It is part of the function signature, is checked at run time, and drives the tests of `rsfx test`.

```rust
fn half_up(n: u64) -> u64
    requires n < 1_000
    ensures result * 2 >= n
{
    (n + 1) / 2
}
```

| Clause | Who must satisfy it | When it is checked |
|---|---|---|
| `requires <expr>` | the caller | at the start of each call, including in release builds |
| `ensures <expr>` | the function; `result` is its return value | after the body, in debug builds and in `rsfx test` |
| `covers <expr>` | the tests | in `rsfx test` only |

An expression is plain Rust over the arguments and `result`, with one addition: [`old(...)`](#the-value-before-the-call-old). A clause may appear more than once, and commas separate several expressions. In an `ensures`, a by-value argument has the value it had before the call, so it must be `Clone`.

To prove a contract for all inputs instead of only testing it, see [Verification with Verus](../verification/).

## Vacuous contracts

`ensures true` is not a contract. `rsfx check` warns (`W0401`) about a clause that is always `true`, about `requires false`, and about a clause that references no argument, `self`, `const` generic, or `result`. Such a clause does not satisfy `#[require_contracts]`.

## The value before the call (`old`)

For a `&mut` argument, and for a field of `&mut self`, an `ensures` sees the value after the body has run. `old(<expr>)` is the value `<expr>` had on entry to the function:

{{< file-example "old_values.rsfx" >}}

`<expr>` is evaluated once, after the `requires` has passed and before the body runs, and only where the `ensures` is checked: in debug builds and in `rsfx test`. `old(...)` may also appear in a `covers`.

Only the value of `<expr>` is saved, so an argument referenced only inside `old(...)` needs no `Clone`. Write an expression whose value can be saved:

- `old(n)` of an `n: &mut T`, or `old(whole)` of a value that is not `Copy`, moves a value that the body needs, and rustc rejects it (`E0382`). Write `old(*n)`, `old(whole.len())`, or `old(whole.clone())`.
- It is evaluated on every call, regardless of the surrounding expression. `v.is_empty() || old(v[0]) == 1` panics when `v` is empty: write `old(v.first().copied())`.

`E0414` reports an `old(...)` that has no value from before the call:

- in a `requires`, which is checked before the body runs anyway;
- around `result`, or around another `old(...)`;
- around no expression, or more than one;
- around a name that the same contract binds outside the `old(...)` (`Some(n) if n == old(n)`): rename that binding;
- in a macro whose arguments `rsfx` cannot parse.

A function, tuple struct, variant, `const`, `static`, or argument of the program named `old` keeps its meaning, as does an item that a `use` imports as `old`; `rsfx`'s `old(...)` is then not available in that scope. `rsfx` does not detect an `old` that comes from another crate only through a `use krate::*;`, or from the expansion of a macro that it cannot expand, such as a macro of another crate.

When a function with an `old(...)` destructures an argument in its signature (`(a, b): (u32, u32)`), the generated Rust runs the body in a closure. A closure cannot return a borrow of a captured argument: `rsfx` reports `E0113` for a `&mut`, and rustc reports the other cases (`captured variable cannot escape`). In that case, bind the argument to a plain name.

Verus receives the same meaning: `old(v.len())` is lowered to `(old(v).len())`, and a `&mut` argument outside `old(...)` to `final(v)`. An argument whose type contains a `&mut` (`Option<&mut T>`) has no such form: a function with an `old(...)` of such an argument is `NOT COVERED`.

## Deterministic property-based testing (`rsfx test`)

`rsfx test` runs `#[property]` functions with seeded deterministic generators, automatic shrinking, branch coverage reporting, `#[mock(Effect)]` test handlers, and automatic testing of `ensures` clauses:

{{< file-example "pbt_chemistry.rsfx" >}}

Run it with:

```sh
rsfx test examples/pbt_chemistry.rsfx
```

Every run generates the same inputs, 1000 for each function. A value in the code (`cases = 200`, `seed = 42`) or on the command line (`--cases`, `--seed`) changes that, and `--only <text>` tests only the functions whose names contain the text.

A `#[property]` passes when it returns `true`, or, if it returns nothing, when it completes. To discard some inputs, return an `Option<bool>` and return `None` for them. `rsfx test` constructs a value of a type of the program with its [`#[generator]`](#generators-generator) if it has one, and otherwise the way other code would: with its functions, or from its fields where the fields are visible.

## Generators (`#[generator]`)

The values of some types come only from another type, so `rsfx test` finds no constructor and reports `SKIPPED`. `#[generator]` marks a function that constructs such a value from arguments that `rsfx test` can generate:

{{< file-example "custom_generator.rsfx" >}}

A counterexample shows the call with the smallest arguments that fail. If `doubled` returns `of.total / 2`:

```text
FAILED ledger::doubled (seed=13757245211066428519, minimal counterexample: of=snapshot([1])): rsfx ensures failed: result >= of.total
```

- For a type with a generator, `rsfx test` uses only the generator, wherever it needs a value of the type: not the constructors, and not the fields, even if they are visible.
- To reject some arguments, return an `Option` or a `Result`: `rsfx test` generates others for a `None`, an `Err`, or a panic.
- Construct the value through the functions of the type. A generator in a module that sees the private fields can also construct a value that the program never could, and a test may then fail on it.
- Put a generator that is only for tests in a `#[cfg(test)]` module.

A generator is a function of a module, not a method. It has no effects, is neither `async` nor `unsafe`, and has no type or `const` parameter. It returns a struct or an enum of the program that has no such parameter either, and a type has at most one generator. An `impl Trait` may be the error of a `Result`, but not an argument of a `type` that contains the struct or the enum. `rsfx check` reports any other `#[generator]` as `E0415`. Write the function outside of a macro: rustc rejects a `#[generator]` that a macro generates.

## Test results

| Status | Meaning |
|---|---|
| `PASS` | The property or contract held in every case. |
| `SMOKE` | It ran without a panic, but it contains no check that could have failed. |
| `FAILED` | It did not hold. The minimal counterexample and the seed follow. |
| `UNCOVERED` | No passing case satisfied a `covers`. |
| `NOT TESTED` | No input satisfied the `requires`. |
| `SKIPPED` | It cannot be tested; the reason is given: it is `async`, is a method of a trait, or has an effect without a mock. |

`FAILED`, `UNCOVERED` and `NOT TESTED` make the command fail, and so does a run in which nothing could be tested. A counterexample is printed as readable Rust:

```text
FAILED wrong (seed=17911839290282890590, minimal counterexample: n=30): rsfx ensures failed: result < 10
```

`SMOKE` is counted separately from `PASS`. To turn it into a `PASS`, give the function an `ensures`, make the `#[property]` return a `bool`, or write an `assert!` in it.

`rsfx test` runs on the machine where you call it: it tests the code that the `#[cfg(...)]` attributes include there, with the features that `cargo` would enable, and reports the rest as `SKIPPED`.

## Coverage conditions (`covers`)

A test may pass even though every input took the same branch, such as a parser that rejected them all. `covers <expr>`, written next to `requires` and `ensures`, states a condition that at least one passing case must satisfy (`covers result.is_ok()`); when none does, `rsfx test` reports `UNCOVERED` and fails. It is a plain Rust expression over the arguments and `result`, and may use `old(...)`. It guarantees nothing to callers: it is omitted from `emit-rust`, `build`, `run`, and Verus, and does not satisfy `#[require_contracts]`.

For a `#[property]`, `rsfx test` also reports, without being asked, the code that no test case reached (`line 4 was not covered by any case`). This does not fail the test. A branch that only returns a constant (`return false`, `None`), panics, or is a `continue` or a `break` without a value is not counted.

## Mutation testing (`rsfx mutate`)

A `PASS` shows that a function satisfies its contract, not that the contract would detect a wrong implementation. `rsfx mutate <file>` changes the program in one place at a time, runs the tests of `rsfx test` on each changed program (a mutant), and reports the mutants that no test detects. In `clamp.rsfx`, the contract is too weak:

```rust
pub fn clamp(n: u32, most: u32) -> u32
    ensures result <= most
{
    if n > most { most } else { n }
}

fn main() {}
```

`rsfx test` reports `PASS`, and `rsfx mutate clamp.rsfx` prints:

```text
SURVIVED clamp.rsfx:3 clamp: `{ if n > most { most } else { n } }` -> `{ 0 }` (1 more on this line)
SURVIVED clamp.rsfx:4 clamp: `n > most` -> `true` (1 more on this line)
4 MUTANT(S): 2 SURVIVED, 2 NOT RUN
```

The contract holds even if the function always returns `0` or `most`. With `ensures result == n.min(most)`, every mutant is detected.

Every mutant is compiled, so a run takes much longer than `rsfx test`. For daily work and in CI, test only what changed; test the whole program at milestones, such as before a release:

```sh
git diff main | rsfx mutate lib.rsfx --in-diff -
rsfx mutate lib.rsfx
```

`--in-diff` selects the mutants on the lines that a unified diff added or changed, and all mutants of a function whose contract it changed or from whose body it only removed lines. The new version in the diff must be the one in your files. `--only <text>` selects the functions whose names contain the text. The source files are never modified.

Look at each survivor: either strengthen a contract or add a `#[property]`, or, if the mutant behaves like the program, exclude it as [equivalent](#your-own-mutants-and-equivalent-ones). The number of mutants is not a goal.

| Outcome | Meaning |
|---|---|
| `DETECTED` | A test failed. |
| `SURVIVED` | Every test passed. After the first survivor of a line, its other mutants are `NOT RUN`: the same change to the contract may detect them, too. |
| `NO COVERAGE` | No test calls the function. |
| `TIMEOUT` | The tests did not end within the time limit: five times what the unchanged program takes and at least 20 seconds, or `--timeout <seconds>`. |
| `COMPILE ERROR` | `rsfx` or `rustc` rejected the mutant. |
| `EQUIVALENT` | You excluded it. |

A `SURVIVED` makes the command fail. If the tests of the unchanged program fail, no mutant is tested, and the command fails. The output has a line for each mutant, except that the built-in mutants of a function that no test calls share one, and those that are `DETECTED`, `NOT RUN` or `EQUIVALENT` are only counted. `--json` prints every mutant.

### What is changed

- The body of a function becomes a fixed value of its return type: nothing, `true` and `false`, `0` and `1`, `0.0`, `String::new()`, `None`, or `Vec::new()`.
- A statement that only calls or assigns is deleted.
- The condition of an `if` or of a `match` arm becomes `true` and `false`.
- `<` and `<=`, `>` and `>=`, `==` and `!=`, `&&` and `||`, `+` and `-`, `*` and `/` are swapped, except where that makes no difference or another mutant covers it.

Contracts, functions with `#[property]` or `#[generator]`, `#[cfg(test)]` code, the `main` of the program, macro definitions, the arguments of macro calls, and implementations of `Debug` and `Display` are not changed. A mutant is tested with the inputs of the unchanged program and, if it adds numbers to the code, with inputs from those as well.

### Your own mutants, and equivalent ones

A mistake that is specific to your program, such as a wrong business rule, can be listed in a TOML file for `--mutants <file>`. The same file excludes built-in mutants that no test can detect:

```toml
[[mutant]]
name = "the else branch returns 0"
file = "clamp.rsfx"
replace = "else { n }"
with = "else { 0 }"

[[equivalent]]
file = "price.rsfx"
replace = "total == 0"
with = "false"
reason = "the other branch also returns 0 for a total of 0"
```

`file` is relative to the directory of the program, and `replace` is text that occurs exactly once in it; it may be any code, including a contract or a type. With the weak contract above, the output has the line:

```text
SURVIVED clamp.rsfx:4 clamp: `else { n }` -> the else branch returns 0
```

You expect your own mutants to be detected, so a `NO COVERAGE` or a `COMPILE ERROR` of one makes the command fail as well. With `detected_by = "check"` in a `[[mutant]]`, `rsfx check` must reject it instead of a test: use it to confirm that a rule of a module, such as `#[no_swallow]`, applies to the code. Any error of `rsfx check` counts, also one of `rustc` about a typo in `with`; `--json` shows the error, so that you can confirm that it is the one you expect. `--in-diff` does not limit your own mutants, and `--only` also selects them by their names.

An `[[equivalent]]` describes a mutant that behaves like the program itself, as in this `price.rsfx`:

```rust
pub fn price(total: u32) -> u64
    ensures result == u64::from(total) * 3
{
    if total == 0 { 0 } else { u64::from(total) * 3 }
}
```

If no built-in mutant matches an entry any longer, because the code has changed, it is an error: remove the entry.

## Effects in a test (`#[mock]`)

A function with effects needs a handler for each of them. `#[mock(Effect)]` marks a type as a handler for tests. `rsfx test` generates values of it like values of any other type, so the function is tested on many states, and a counterexample shows the state along with the arguments:

{{< file-example "mocked_store.rsfx" >}}

If `withdraw` empties the account before it checks the amount, the property fails:

```text
FAILED bank::an_error_takes_nothing (seed=15335595408977774596, minimal counterexample: from="", amount=2, Accounts=Memory::open(Memory::new(), "", 1)): property returned false
```

One type may handle several effects (`#[mock(Read, Store)]`). Put a mock that is only for tests in a `#[cfg(test)]` module. Without a mock, a function is `SKIPPED`, and for a `#[property]` it is an error. Two effects need no mock: a `Clock` whose only method is `fn now(&self) -> u64`, and a `Draw` whose only method is `fn next_u64(&mut self) -> u64`.
