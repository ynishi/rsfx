---
title: Verification with Verus
weight: 7
---

`rsfx test` tries a contract with many inputs. `rsfx verify` proves it for all of them: it hands the functions with contracts to [Verus](https://github.com/verus-lang/verus), and leaves the rest of the program alone. So you can begin with one function.

{{< file-example "verified_limits.rsfx" >}}

```sh
rsfx verify examples/verified_limits.rsfx
```

```text
NOT COVERED show examples/verified_limits.rsfx:32: it has the effect `Console`
NOT LOOKED INTO, for want of a contract: scaled
VERIFIED (3 function(s): half_up, cap, limited), 1 NOT COVERED
```

`verus` has to be in your `PATH`, and runs on a Rust toolchain of its own. The release that `rsfx` is tested with stands in the [`mise.toml`](https://github.com/ynishi/rsfx/blob/main/mise.toml) of the repository. `rsfx emit-verus` prints what Verus would be given, and does not need it.

## What the result says

| Line | What it means |
|---|---|
| `VERIFIED (..)` | The contracts of these functions hold for all inputs that meet their `requires`. |
| `NOT COVERED <function> ..` | Verus was not given this one, and why. Its contract is checked only when it runs. |
| `NOT LOOKED INTO, for want of a contract` | A function that was proved calls this one. Nothing was assumed of what it gives. |
| `error[VERUS] ..` | No proof was found, at this line. |
| `NO CONTRACTS` | There is nothing to prove. |
| `NOTHING VERIFIED` | There are contracts, and none of them could be given to Verus. |

An error, and `NOTHING VERIFIED`, make the command fail. `NOT COVERED` beside something that is proved does not: read these lines, or ask for `--json` in CI.

## When there is no proof

- **`possible arithmetic underflow/overflow`**: Verus asks this of every sum, whether the contract speaks of it or not. Without its `requires`, `half_up` fails here for the largest `n`. Say in a `requires` how large the inputs may be.
- **`postcondition not satisfied`**: the `ensures` does not hold, or Verus lacks a fact to see it. Verus looks at one function at a time, and knows of a function that is called only its contract. `limited` holds by the `ensures` of `cap`; if it gave back `scaled(n)`, there would be no proof, until `scaled` has an `ensures`.

Run `rsfx test` first: a counterexample is easier to read than a proof that is missing.

## What is not covered

| Reason | What to do |
|---|---|
| ``it has the effect `..` `` | Move what it computes into a function without effects, and call that. |
| `it is a method of a trait`, ``it is `async` `` | The same. |
| ``it uses `format!` ``, or another macro but `vec!` | The same. |
| ``its contract calls `f`, which is no `spec` function`` | Write in the contract what `f` says. |
| ``it calls `f`, which is not covered itself`` | See what is said of `f`. |
| ``it uses `x`, which is of another crate`` | Keep it out of the function that is to be proved. |
| `Verus says: ..` | Verus has no words for this part of Rust or of `std`. |

`rsfx` leaves such a function out because it would keep Verus from proving any other.

An `ensures` may speak of a `&mut` argument, and of its value [before the call](../contracts-and-testing/#the-value-before-the-call-old).

## Platforms and features

A contract has to hold wherever the function is compiled. Where the `#[cfg(...)]`s give Verus another program to prove ([Platforms & Features](../platforms-and-features/) says which there are), `rsfx verify` proves each, whatever it is run on, and `rsfx emit-verus` prints each behind a line that says where it is:

```text
error[VERUS] main.rsfx:12: postcondition not satisfied (where `windows`)
```

`VERIFIED` is said only of all of them. With too many choices to look at, `rsfx verify` says in how many a proof was found (`PROVED in 20 of at most 2048 ways ..., and not verified`), and fails. Functions with contracts that hang on fewer features, or a `compile_error!` for the choices that are not meant, bring the number down.

A contract that does not hold on a target for which a name of the program is missing fails `rsfx verify`, too, where `rsfx check` only warns of what is wrong there. The message names what is missing. Say with a `compile_error!` which targets the crate is for.
