---
title: Verification with Verus
weight: 7
---

`rsfx test` tests a contract with many inputs. `rsfx verify` proves it for all inputs: it gives the functions with contracts to [Verus](https://github.com/verus-lang/verus), and not the rest of the program. So you can start with one function.

{{< file-example "verified_limits.rsfx" >}}

```sh
rsfx verify examples/verified_limits.rsfx
```

```text
NOT COVERED show examples/verified_limits.rsfx:32: it has the effect `Console`
NO CONTRACT, so nothing is assumed about: scaled
VERIFIED (3 function(s): half_up, cap, limited), 1 NOT COVERED
```

`verus` must be in your `PATH`, and runs on its own Rust toolchain. The [`mise.toml`](https://github.com/ynishi/rsfx/blob/main/mise.toml) of the repository pins the Verus release that `rsfx` is tested with. `rsfx emit-verus` prints the input for Verus, and does not need Verus.

## Result lines

| Line | Meaning |
|---|---|
| `VERIFIED (..)` | The contracts of these functions hold for all inputs that meet their `requires`. |
| `NOT COVERED <function> ..` | Verus was not given this function; the line states why. Its contract is checked only at run time. |
| `NO CONTRACT, so nothing is assumed about` | A verified function calls this one. The proof assumes nothing about its return value. |
| `error[VERUS] ..` | Verus found no proof at this line. |
| `NO CONTRACTS` | There is nothing to prove. |
| `NOTHING VERIFIED` | There are contracts, but none of their functions could be given to Verus. |

An error or `NOTHING VERIFIED` makes the command fail. `NOT COVERED` alongside verified functions does not: read these lines, or use `--json` in CI.

## When verification fails

- **`possible arithmetic underflow/overflow`**: Verus checks every arithmetic operation for this, whether or not the contract mentions it. Without its `requires`, `half_up` fails here for the largest `n`. Bound the inputs in a `requires`.
- **`postcondition not satisfied`**: the `ensures` does not hold, or Verus lacks a fact needed to prove it. Verus verifies one function at a time, and knows only the contract of a called function. `limited` is proved from the `ensures` of `cap`; if it returned `scaled(n)`, the proof would fail until `scaled` has an `ensures`.

Run `rsfx test` first: a counterexample is easier to understand than a failed proof.

## What is not covered

| Reason | Fix |
|---|---|
| ``it has the effect `..` `` | Move the computation into a function without effects, and call that function. |
| `it is a method of a trait`, ``it is `async` `` | The same. |
| ``it uses `format!` ``, or another macro but `vec!` | The same. |
| ``its contract calls `f`, which is not a `spec` function`` | Inline the condition of `f` into the contract. |
| ``it calls `f`, which is not covered itself`` | See the reason reported for `f`. |
| ``it uses `x`, which is from another crate`` | Keep `x` out of the function to be verified. |
| `Verus reports: ..` | Verus does not support this part of Rust or of `std`. |

`rsfx` excludes such a function because it would prevent Verus from verifying the others.

An `ensures` may refer to a `&mut` argument, and to its value [before the call](../contracts-and-testing/#the-value-before-the-call-old).

## Platforms and features

A contract must hold in every configuration where the function is compiled. When the `#[cfg(...)]` attributes give Verus different programs for different configurations ([Platforms & Features](../platforms-and-features/) describes configurations), `rsfx verify` verifies each, regardless of the machine it runs on, and `rsfx emit-verus` prints each after a line that names its configuration:

```text
error[VERUS] main.rsfx:12: postcondition not satisfied (where `windows`)
```

`VERIFIED` is reported only when all of them are verified. With too many configurations to check, `rsfx verify` reports in how many it found a proof (``PROVED in 20 of at most 2048 `#[cfg(..)]` configurations, and not verified``), and fails. To reduce the number, make the functions with contracts depend on fewer features, or add a `compile_error!` for the unsupported combinations.

A contract that does not hold on a target where a name of the program is unresolved also fails `rsfx verify`, although `rsfx check` only warns about errors there. The message names the unresolved name. Declare the supported targets with a `compile_error!`.
