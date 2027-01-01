---
title: Effects & Capabilities
weight: 2
---

In `rsfx`, side effects are declared as traits annotated with `#[effect]`. Functions specify which effects they require in a `with { ... }` clause, and callers supply concrete handlers with `using`.

## Defining and discharging an effect

{{< file-example "clock.rsfx" >}}

`rsfx` lowers capability passing directly to Rust references (`&dyn Trait` / `&mut dyn Trait`), so there is no custom runtime and standard `rustc` borrow checking applies everywhere.

## Mutable capabilities, grades, and domain aliases

Effect sets can be named with `type Policy = { ... };` to define reusable domain boundaries, including `mut` requirements and exact call counts (`Effect[1]`):

{{< file-example "approval_workflow.rsfx" >}}

Write the modifiers (`mut`, `[1]`, `(Open -> Committed)`) on the effects inside the alias, not where the alias is used. An alias name takes no modifier in a `with`, in another alias, or in `#[allow_effects(..)]` (`E0103`).

## Items of an `extern` block

For an `extern` block at module level, calling one of its `fn`s requires `Ffi`, and using one of its `static`s requires `Static`. The same applies to an item marked `safe`: `safe` is a statement about memory safety only, not about other side effects of the function:

```rust
unsafe extern "C" {
    safe fn abs(n: i32) -> i32;
    safe static environ: usize;
}

fn distance(n: i32) -> i32 with { Ffi } { abs(n) }

fn variables() -> usize with { Static } { environ }
```

The same applies to an `extern` block inside a function body. `rsfx` resolves names in a body by block scope, as `rustc` does: an item is in scope in the whole block that declares it, and shadows an item of the same name outside the block. The effects of a function declared in a body, also in a `mod` in the body, must be declared by the enclosing function. All of this also applies to the items that a `macro_rules!` of the program or of the body declares there.

## Macro expansion

`rsfx` checks the expansion of a `macro_rules!` of the program in a module as if it were written at the macro invocation. The functions and `impl`s in the expansion must declare their effects, and its `static`s, `extern` blocks, `use`s, types and modules are resolved by name. The [module rules](../module-rules/) and the requirements on the `impl`s of a `#[linear]` struct apply to it as they do to written code: what a rule does not check in written code, it does not check in an expansion. A diagnostic about the expansion points at the line of the invocation and names the macro. The same applies to an invocation among the members of an `impl`, a trait or an `extern` block. A `#[cfg(..)]` in an expansion is evaluated as in written code.

For an invocation in a function body or in a contract, `rsfx` checks the code that it generates, not the rules of the macro that do not match, as if it were written at the invocation: a name refers to a variable or to an item as `rustc` resolves it. The items and `use`s that an invocation declares are in scope in the whole block, or the `mod` in the body, with the invocation, and shadow items of the same name outside it. An invocation among the members of an `impl`, a trait or an `extern` block in a body declares members of it. A diagnostic about the generated code points at the line of the invocation and names the macro, and one about a use of a declared item points at that use. An argument counts where the expansion has it, as often as the macro uses it: `rsfx` does not check one that the macro drops or passes to `stringify!`. Code in the arguments that a `#[cfg(..)]` excludes is not checked; the page [Platforms & Features](../platforms-and-features/#macro-arguments) lists the macros to which this applies.

`rsfx` passes a capability by adding it to the call in the generated Rust, and it does not change the rules of a macro. So a call that needs a capability can be in an argument of an invocation, but not in the rules: `m!(put(1))` is accepted if the macro uses the argument as it is, and `E0107` reports the invocation if `put(1)`, or only the parentheses of the call, are in the rules. It also reports an argument that the macro uses more than once if only some of the uses need the capability. Write such a call outside of the macro.

If `rsfx` cannot expand an invocation in a body or in a contract, it looks for effects and allocations in all the rules of the macro and ignores the `#[cfg(..)]`s, and it checks all of the arguments as if the macro used them. This happens if the invocation matches no rule, if `rsfx` cannot determine which rule matches or does not support the syntax of the macro, or if the invocation leads to more than 1000 different invocations or is nested more than 128 macros deep. It also happens if `rsfx` would check generated code more than 4000 times for one invocation: the code of an equal invocation is checked again if it is in another block that declares items, or if the variables in its arguments are different ones. All of the arguments are also checked if it is not certain which macro is invoked: with a path to another crate, or if a `use` that `rsfx` cannot parse, such as `use $path;`, may import the name.

`#[no_swallow]` and `#[no_wildcard_match]` check neither the code nor the arguments of such an invocation, nor of one for which it is not certain which macro is invoked. If it is in the code of another macro, they still check the code around it. They also do not check an invocation in the body if the code that it generates cannot be parsed in its place (such as a `let` where a value is expected), if all the invocations of the body would together add more than 60000 bytes to it (`rsfx` then leaves out those that do not fit), or if the code would be nested more than 60 levels deep, or deeper than the body as written if that is deeper. Each block, expression, pattern and type is a level, so `a + 1 + 1` has a sum in a sum. For `#[seal_fields]`, the rules of the macro of such an invocation are checked [where they are written](../module-rules/#sealed-fields-seal_fields). `#[no_alloc]`, `#[owns]` and the check of effects still check the code that the invocation generates if only one of these limits is exceeded, or if the invocation is among the arguments of one that `rsfx` cannot expand. The check of effects and linear values checks that code along its control flow, as if it were written in the place of the invocation. It stops if such invocations inside one another are together nested more than 170 levels deep, or if it would check more than 400000 tokens for one invocation in the body: code that a macro uses twice, or that is in a loop, counts each time. Then the arguments count as they are written, the rest of the code is searched for effects without counting them, and a linear value in the arguments is not reported, because `rsfx` does not know what becomes of it.

An invocation that is not checked may leave the function, and so may one of a macro of another crate. `#[no_swallow]` therefore does not report an `Err(_)` arm that ends with one. It does report the arm if code follows the invocation, as in `{ note!("failed"); 0 }`. A macro of the standard library that continues, such as `println!`, and one of `log` or `tracing`, such as `warn!`, does not count as handling the error.

For the same reason, the checks of grades, states and linear values ignore a branch with such an invocation where it joins another branch, if the code of the macro may leave the function or a loop: with a `return`, a `?`, a `break`, a `continue`, a macro that panics, or one that `rsfx` does not know. In `if c { token.close() } else { fail!() }`, the value is not reported as lost. It is not reported either if the branch in fact continues and loses it. A branch counts as usual if no other branch is without such an invocation. The same applies to an iteration of a loop: the `tick()` in `while c { tick(); stop!(); }` counts neither for a next iteration nor after the loop, because the code gets to neither of them if `stop!` always returns. If `stop!` in fact continues, `rsfx` misses that the loop uses the effect any number of times. If uses are left out in this way and the number of the others does not match the grade, `E0301` says so.

The items that such an invocation declares are not known, so `rsfx` does not check what uses them: a name that the macro or the arguments show as that of an item (`fn now`, `use m::now`) counts as no item outside the block of the invocation. The warning `W0408` reports an invocation that may declare an item, with the reason.

```rust
macro_rules! counter {
    ($name:ident) => {
        static $name: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    };
}

counter!(HITS);

// With `with {}`, this is `E0101`.
fn hit() -> u64 with { Static } {
    HITS.fetch_add(1, std::sync::atomic::Ordering::SeqCst)
}
```

A macro expansion cannot contain a `with` clause or a contract, so write a function that has an effect, or a `pub fn` of a module with `#[require_contracts]`, outside the macro. A macro can generate a handler (`impl Clock for ..`).

`rsfx` does not check the items of an invocation that it cannot expand: a macro from another crate, a macro whose rules use unsupported syntax such as `${count(..)}`, an expansion in a module that is nested more than 8 macros deep (as with a recursive macro), and an invocation that leads to more than 10000 invocations, itself included. For a macro of the program, the warning `W0408` reports the invocation and the reason: write out what it generates, or simplify the macro. `rsfx` does not resolve a macro through a name that a `use` gives it (`use a::say as shout;`).

`rsfx test` cannot construct values of a type in a `mod` that a macro expands to: write out that `mod`, or write a [`#[generator]`](../contracts-and-testing/#generators-generator) for the type outside the macro.

## `impl` methods and higher-order closures

Effect propagation works across inherent `impl` methods and closures marked with `with ||`:

{{< file-example "retry_loop.rsfx" >}}

## Multi-file modules

Standard Rust `mod` declarations resolve `.rsfx` submodules (`ports.rsfx`, `usecase.rsfx`, etc.) and share `#[effect]` traits, effect aliases, and `#[linear]` types across files. See `examples/multi_mod/` for a runnable multi-file example.

An effect name must be unique in a program: a second `#[effect]` declaration with the same name is a duplicate definition, and the error names both locations (`E0114`). Declarations count as one only when they are identical and are in modules with the same path, as when `#[cfg(..)]` selects one of them.

## Types of one name

Two modules may declare a type of one name. A type is the place where it is declared and its name, so a rule uses the properties of the type that the value comes from: `#[linear]`, the effects and allocations of its methods, its fields and variants. A type or a trait with the name of an `#[effect]` of another module is not the effect, and a type of the program with the name of a type of the standard library, such as `File` or `Result`, is another type. An `impl` belongs to the type that its path names, also through a `use .. as` or a `type`.

Where `rsfx` does not know the place of a type, every type of that name may be meant, and a rule uses only what holds for all of them. So `rsfx` does not report what may be an error in these cases:

- Two functions that a call may lead to, such as `get` of `impl W<u8>` and of `impl W<u16>`, return types of one name from different modules, and only one of the types is linear, or otherwise differs in a property.
- The place of the type of a value is not known, and the types of that name differ in the property that a rule asks for.
- An associated type is not followed where an `impl` for any type (`impl<X> Make for X`) declares one of its name, or where the trait and the type arguments do not tell which `impl` is meant.
- The arguments of a `type` with a `const` parameter are not followed.

## User-defined effects with a built-in name

`rsfx` has built-in effects for side effects outside the program: `Console`, `FS` (or `Fs`), `Clock`, `Net`, `STM` (or `Stm`), `Async`, `Blocking`, `Alloc`, `Env`, `Process`, `Thread`, `Random`, `Static` and `Ffi`. An `#[effect]` trait or struct may use one of these names. It is then a different effect. The unqualified name refers to yours, and declaring it does not permit the standard library operations:

```rust
#[effect]
trait Clock { fn now(&self) -> u64; }

fn stamp() -> u64 with { Clock } { Clock::now() }

fn wall() -> std::time::SystemTime with { std::Clock } { std::time::SystemTime::now() }
```

`std::Clock` is the built-in effect of `rsfx`, written inside `{ .. }` like any other effect. `stamp` does not declare it, so a call of `std::time::SystemTime::now()` in `stamp` is `E0101`. A handler (`impl Clock for ..`) may call the standard library as any handler may, and a function that the handler calls and that reads the clock declares `with { std::Clock }`. A type parameter of a function shadows a built-in name in the same way.

When nothing in the program has the name, `Clock` and `std::Clock` are the same effect. The restrictions on a built-in effect (`STM` with I/O, `Blocking` in `async`, `Alloc` under `#[no_alloc]`) also apply to your effect of the same name.

The definition of an effect may depend on the platform. [Platforms & Features](../platforms-and-features/) explains how `rsfx` handles `#[cfg(...)]`.
