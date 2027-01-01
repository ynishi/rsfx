# Changelog

All notable changes to this project are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to
[Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

### Added

- `rsfx fmt <file>..` formats `.rsfx` files in place, with the module files that they include. `rustfmt`, which must be in your `PATH`, lays out the Rust, with the `rustfmt.toml` that applies to the file, and `rsfx` lays out its own syntax: clauses, effect rows, `using`, and its attributes. `--check` changes nothing, prints the name of each file that is not formatted, and exits non-zero if there is one (#113).

### Changed

- `#[no_swallow]` and `#[no_wildcard_match]` now check the code that a call of a `macro_rules!` of the program generates in a function body, and its arguments, as if the code were written there. A program that was accepted may now be rejected (`E0408`, `E0410`) if a macro discards an error or has a catch-all arm, or if it makes the `Result` that the function discards. An `Err` arm that calls a macro which panics is accepted now, and so is one that ends with a macro of which `rsfx` does not know what it does, such as one of another crate. The message has the line of the call and names the macro; for code in an argument, it has the line of that code. The page "Effects & Capabilities" of the documentation lists the calls that are not checked (#105, #120).
- `#[seal_fields]` now checks the rules of a macro where a function body calls it, with the types known there. A program that was accepted with the warning `W0405` may now be rejected (`E0412`): if the value that a macro makes, or gets as an argument, is one of the sealed struct. The message has the line of the call and names the macro with its module. The warning is gone where the field is one of another struct, or where the macro drops the argument. The rules of a macro are still read where they are written if no call in a body uses them, if a call among the items of a module, or one in a type, a discriminant or a signature, leads to them, or if a call cannot be expanded (#109, #117).
- `#[no_alloc]` now knows the type of the value that a macro makes, and `Self` in the rules of a macro refers to the type of the `impl` with the call, as in `rustc`. A function that was accepted may now be rejected (`E0404`), and one that was rejected because of a function of the module with the same name is accepted (#107, #108, #117).
- The messages of `E0404` and `E0405` name the macro if the code is in its rules. For code in an argument, they have the line of that code, and not that of the call (#117).

### Fixed

- `#[allow_swallow]` and `#[allow_wildcard_match]` now work on a method in the `impl` of a trait, on a default method of a trait, and on an `extern "C"` function. They had no effect there, and `rustc` rejected them. On a function without a body they are not needed, so they are `W0403` and `W0404`. In code that a `#[cfg(..)]` removes for `rustc`, such as that of `#[cfg(test)]`, they are checked as well: one without a reason is an error now (#109).

## [0.4.0] - 2026-12-31

### Upgrading from 0.3

`rsfx check` finds uses that 0.3 missed, so a program that 0.3 accepted may now be rejected. These are the places that most often need a change; the details are below.

- `E0101` where an effect was hidden: in the code that a `macro_rules!` generates, in a `safe` item of an `extern` block, or behind an item that a function body declares. Declare the effect.
- `E0402` where a module under `#[deps(..)]` uses another one in a signature, a type, a contract, a macro or a `use`, or where the list of a nested module allows more than that of an enclosing one: list the module, or go through a listed one.
- `E0403` where a public `extern "C"` function is under `#[require_contracts]`: write `#[no_contract = "<reason>"]`.
- `E0404` where a `#[no_alloc]` function allocates through a macro, an alias, or the clone of a type that a body declares.
- `E0405` where a type that a module `#[owns(..)]` is constructed outside of it, also as a unit struct, as a variant without fields, or in a `const`: call a function of the module.
- `E0201` where a `#[linear]` value is passed only to a macro that drops the argument: consume it outside the macro.
- `E0408`, `E0410` and `E0412` where the type is declared in a function body, or a macro generates the function.
- `rsfx test` tests more functions, so it may find a `FAILED` that 0.3 did not: those with a `u128` or an `i128`, those in a module with its own `Option` or `Result`, and a `#[property]` that returns a `bool` under another name.

### Added

- `rsfx test` generates `u128` and `i128` values over their full range, so a function that takes one, or a type that contains one, is no longer `SKIPPED` and may now fail (#82).
- `#[generator]` marks a function with which `rsfx test` constructs the values of a type, such as one whose values come only from a method of another type. Its arguments are generated and shrunk, and it may return the type, an `Option` or a `Result` of it. `E0415` reports a generator that cannot be used (#83).
- `rsfx mutate <file>` finds weak contracts by mutation testing: it changes the program in one place at a time, runs the tests of `rsfx test` on each changed program, and reports the changes that no test detects. `--in-diff` tests only what a unified diff changed (`git diff main | rsfx mutate lib.rsfx --in-diff -`), and `--mutants` reads a TOML file with mutants of your own and with those to exclude as equivalent. The source files are never modified (#111).

### Changed

- Messages, the guide, and `--help` use established technical terms. Scripts that match message texts need an update; codes and `--json` fields are unchanged (#81).
- `#[deps(..)]` now checks every path of a module, so a program that was accepted may now be rejected (`E0402`). This covers the signature of a function, a type, an `impl`, a contract, a `const`, macro arguments, a `macro_rules!`, every form of `use`, and a `with` that names an alias by its path. `rsfx` resolves a path through the `use` declarations of the enclosing modules, including one that renames such a module (`use super as s;`): when the root has `use low::f;`, `crate::f` resolves to `low`. List the module that the message names, or go through a listed module: an item that it re-exports with `pub use` counts as part of it. A `use` that resolves to an unlisted module is reported once for each list, at the `use` (#74).
- A module nested in one with `#[deps(..)]` must now satisfy that list even when it has its own list, which could previously allow more. A program that was accepted may now be rejected (`E0402`), and the message names the module that has the list: "not listed in `#[deps(...)]` of `app`". Add the entry there, or move the module out of that one. Modules nested in the same module still need no entry in its list to use one another (#76).
- Calling a `safe fn` of an `extern` block now requires `Ffi`, and using a `safe static` or an `unsafe static` requires `Static`, as for items without `safe` or `unsafe`. A program that was accepted may now be rejected (`E0101`): declare `with { Ffi }` or `with { Static }`. A contract, the value of a `const` or a `static`, and the `drop` of an `impl Drop` have no `with` clause that could allow it, so remove the call there. `#[deps(..)]` now also checks the types in the signature of such an item (`E0402`) (#70).
- Under `#[deps(..)]`, a struct with an `rsfx` attribute or an `impl` header that `rsfx` cannot parse is `E0001` (#74).
- A call to a `macro_rules!` of the program is now checked as if its expansion were written at the call site, both in a module and among the members of an `impl`, a trait, or an `extern` block. A program that was accepted may now be rejected. A function that reads a `static mut`, calls a foreign function, or uses a `std::time` item that a macro declared is `E0101` unless it declares the effect, as is a macro-generated function that performs an effect. Code that allocates under `#[no_alloc]` is `E0404`. The message has the line of the call and names the macro: "(in the expansion of `declare!`)". A macro cannot generate a `with` clause, so write a function that performs an effect outside the macro. In the expansion of a call in a module, when a macro declares a local variable with the same name as a variable passed to the call, `rsfx` treats the two as one: rename the local variable in the macro. The page "Effects & Capabilities" of the documentation lists the calls that are not expanded (#80).
- The expansion of a `macro_rules!` of the program is now checked by the same rules as written code, except `#[deps(..)]` and `#[seal_fields(..)]`, which read the macro where it is defined; `#[no_swallow]` and `#[no_wildcard_match]` do not check the expansion of a call in a function body yet (#105). A rule that does not check a kind of function in written code, as `E0403` does not check a method in the `impl` of a trait, does not check it in an expansion either. A program that was accepted may now be rejected if a macro generates: a `pub fn` in a module with `#[require_contracts]` (`E0403`; a macro cannot generate a contract, so write the function outside the macro), a function that constructs an owned entity outside the module with `#[owns(..)]` (`E0405`), a discarded `Result` under `#[no_swallow]` (`E0408`), a wildcard arm under `#[no_wildcard_match]` (`E0410`), an `impl` that copies a `#[linear]` struct (`E0202`), or an `impl Drop` for a `#[linear(ghost)]` struct (`E0205`). A `#[cfg(..)]` in an expansion is evaluated as in written code, also where a call in a function body or in a contract leads to it through other macros (#85).
- `W0408` warns about a call of a macro of the program that `rsfx` cannot expand, and gives the reason: what the call generates is not checked. The exit code does not change (#85).
- The items of an `extern` block in a function body now require their effects, as those of a block at module level do: calling one of its `fn`s requires `Ffi`, and using one of its `static`s requires `Static`. This covers `safe` items, a block in a `mod` in the body, a use before the block, and a use in the arguments or the expansion of a macro. A program that was accepted may now be rejected (`E0101`) (#79).
- A function in a `mod` in a body is now checked like any other function in a body: the enclosing function must declare its effects. A program that was accepted may now be rejected (`E0101`) (#79).
- Names in a body are now resolved by block scope, so `rsfx` finds effects that it missed before. A program that was accepted may now be rejected (`E0101`) if a body uses a `static mut` declared in a `mod` in it, uses an item with an effect through a `type` alias (`type F = std::fs::File; F::open(..)`), or has a `use`, of a name or of a glob, that shadows an item without an effect by one with an effect. The types in a body are resolved the same way: a `static` in it whose type a `use` in the body renames (`use std::sync::atomic::AtomicU32 as A;`), or whose type is a struct declared in the body with such a field, requires `Static`. The return type of a function declared in a body is now known as well: calling `status` on the `std::process::Command` that it returns requires `Process`, and discarding the `Result` that it returns is `E0408` under `#[no_swallow]` (#79).
- `#[no_alloc]` now resolves names in a body by block scope, as the check of effects does, so it finds allocations that it missed before. A program that was accepted may now be rejected (`E0404`) if a body passes a function by value that has the name of a variable of another block, has a `use ..::*` that shadows a function of the module by one that allocates, constructs a type that allocates through an alias (`type V = Vec<u8>; V::new()`), or uses on a type or in a trait of its own a method that a trait of the module provides (`struct S; impl Mk for S {}` and `S::mk()`, where the default `mk` allocates) (#87).
- Types are now inferred in the methods of an `impl` or a trait in a body, and in the value of a `const` or a `static` there. `#[no_swallow]` (`E0408`), `#[no_wildcard_match]` (`E0410`), `#[seal_fields(..)]` (`E0412`, where it was the warning `W0405`) and the check of effects (`E0101`) may therefore reject code there that was accepted (#87).
- For a call of a `macro_rules!` of the program in a function body or in a contract, `rsfx` now checks the code that the call generates, and all the rules of the macro only if it cannot expand the call. A program that was accepted may now be rejected (`E0101`, `E0404`) if a macro

  - calls another one whose name is passed to it (`$f!()`),
  - with a `#[cfg(..)]` declares or imports a name that another macro it calls uses,
  - calls a method on a value whose type its own code tells (`let s = S; s.tick()`),
  - forms a path or a call from a name passed to it (`$a::bad()`),
  - calls a function at the end of a range (`0..bad()`), or
  - puts a `let` or a closure parameter of its arguments, and a later use of that name, into different blocks (#96, #97).
- A `#[cfg(..)]` in the arguments of a macro call in a body now counts as elsewhere, if the macro is one of the standard library or a `macro_rules!` of the program that keeps the attribute. A program that was accepted may now be rejected if such an argument does something that a rule requires, such as consuming a `#[linear]` value (`E0201`), in only some of the configurations: do it in the others as well. If only macro arguments have a predicate, `rsfx` now also checks both of its values, so a message may name the configuration ("where ..") (#92).
- `#[no_wildcard_match]` now also applies to an `enum` declared in a function body. A program that was accepted may now be rejected (`E0410`): list the variants, or add `#[allow_wildcard_match = "<reason>"]` (#93).
- `#[seal_fields(..)]` now resolves the names in a body by block scope, so it finds uses that it missed before. A program that was accepted may now be rejected (`E0412`) if a `use` in another block imports a type of the same name, or if a pattern names the sealed struct by a `type` alias of the body or, in an `impl` in a body, by `Self` (which was the warning `W0405`) (#93).
- A method called on a value of a type declared in a body that does not have it is now that of the `Deref` target of the type, also if the variable has a type annotation. A program that was accepted may now be rejected (`E0101`) if that method has an effect that the function does not declare (#93). If a macro may implement `Deref` for the type (a `derive` or an attribute of another crate, a macro call whose arguments or rules name `Deref`, or a macro of another crate that is called as a statement or an item), `rsfx` does not know the target, and the method may be any of that name in the program.
- `#[no_swallow]` now rejects (`E0408`) `.ok()`, `.unwrap_or(..)`, `.unwrap_or_default()` and `.unwrap_or_else(..)` on a value of a type declared in a body that dereferences to a `Result`, also if the variable has a type annotation, unless the type has a method of its own by that name (#93).
- Two types of one name that the code of two macro calls in a body declares are now told apart. A program that was accepted may now be rejected (`E0404`) if a method of one of them allocates and the other one has a method of the same name that does not (#93).
- `#[no_alloc]` now finds the allocation in the clone of a type that is declared in a function body, as for a type of a module. A program that was accepted may now be rejected (`E0404`) if such a type derives `Clone` and has a field whose clone allocates (`#[derive(Clone)] struct Label { text: Option<Box<u8>> }`), if it has no `Clone` and its `Deref` target has one that allocates, or if a value contains one generic type several times and only the clone of a later one allocates (`(W<u8>, W<String>)`) (#94).
- The type arguments that a `type` alias in a body gives (`type L<T> = W<u8, T>;`, `type O = Option<String>;`) are now those of the type behind it. A program that was accepted may now be rejected (`E0404`) if the clone of such a type allocates (#94).
- `#[require_contracts]` now also applies to a public `extern "C"` function or method, which cannot have a contract. A program that was accepted may now be rejected (`E0403`): add `#[no_contract = "<reason>"]`, which such a function now accepts (#90).
- `Self` in an `extern "C"` method now refers to the type of its `impl`. A program that was accepted may now be rejected (`E0101`) if such a method calls a function that has an effect through it (`Self::say()`), as in any other method (#90).
- `#[owns(..)]` now finds the construction of an owned type in all the code of the program. A program that was accepted may now be rejected (`E0405`) if it constructs one outside the module
  - in an `impl` of a trait, a default method, an `extern "C"` function, a contract, the value of a `const` or of a `static` (also one of `thread_local!`), or an expression in a type,
  - in an expression that `rsfx` did not read, such as a tuple, an array, a `loop`, an `unsafe` block or the arguments of `vec!`,
  - through a `use .. as` or a `type` alias, or as `Self { .. }`, or
  - as a unit struct, as any variant of an owned enum (`Status::Open`), or by a constructor that is passed on as a function (`.map(Line)`).

  Call a function of the module instead (#90).
- The items that a call of a `macro_rules!` in a function body or in a contract generates are now in scope around the call, as if they were written there: in the whole block, or in the `mod`, the `impl`, the trait or the `extern` block in the body that has the call. A program that was accepted may now be rejected
  - if it calls a function of a generated `extern` block, or uses a generated `static mut` or `thread_local!` (`E0101`),
  - if a generated `use` or `type` leads to an item that has an effect (`E0101`), allocates (`E0404`) or is an owned type (`E0405`),
  - if it discards the `Result` that a generated function returns (`E0408`), or hides variants of a generated `enum` behind a wildcard arm (`E0410`), or
  - if a member or an item that a call in an `impl`, a trait or a `mod` in the body generates has an effect (`E0101`), which was not checked.

  Declare the effect, or change the code as if it were written without the macro (#88).
- `W0408` now also warns about a call in a function body or in a contract that `rsfx` cannot expand, if it may generate an item: what uses that item is not checked (#88).
- A `#[linear]` value in the arguments of a `macro_rules!` of the program, or of `stringify!`, is no longer consumed by an argument that the expansion does not have. One that it has still counts as it is written at the call, not as the macro uses it. A program that was accepted may now be rejected (`E0201`) if it passes such a value only to a macro that drops the argument (`ignore!(t.close())`), or that declares a variable of its own with the same name (`m!(t, t + 1)` with `let $n = 3; $e`): consume the value outside the macro (#100).

### Fixed

- An item declared in a function body, such as a `fn`, a `static`, a type, a variant of an `enum` or a `mod`, is no longer mistaken for an item of the same name in the module or in an outer block. A `use` in a block, of a name or of a glob, shadows such an item too, but only in the namespace of what it imports: `use std::time;` does not shadow a variable or a function `time`. A `use ..::*` no longer provides a name that its module does not declare. This applies to effects and to inferred types (#79).
- `#[no_alloc]` (`E0404`) no longer mistakes a function, a type, a `mod`, a `macro_rules!` or a variable of a body for an item of the same name in the module or in the standard library, and a `use` in a block no longer applies outside of that block. A `macro_rules!` of a body is analyzed where it is called, not where it is defined: one that is never called no longer counts, and an allocation in it is reported once, on the line of the call. A variable that the arguments of a macro call bind is still one in the code that the macro generates from them. An allocation in an item declared in a body still counts for the enclosing function (#87).
- A call of a `macro_rules!` in a function body is no longer rejected (`E0101`, `E0404`) for a rule of the macro that does not match the call, or because the macro or the arguments of the call declare a variable or a function with the name of one in the module that has an effect or allocates. A variable that a macro declares and one passed to it are told apart, also if the macro passes its own variable to itself. A variable that a macro declares for the code after its call, or in a pattern of a `match`, is still taken for a function or a `static` of the same name. A `#[cfg(..)]` in a macro that another macro generates is now evaluated. A call with a capability in the arguments of a macro with a `#[cfg(..)]` is no longer `E0107` (#96, #97).
- The rule of a macro that matches a call is now the one that `rustc` chooses if the call has an operator of several characters, a lifetime, or a fragment that another macro passes on (`$e:expr`) (#96).
- A variable in the arguments of a macro call that `rsfx` cannot parse as expressions is no longer mistaken for a function or a `static` of the same name (#79).
- A call to a function declared in a body no longer passes the capabilities of a function of the same name in the module, which `rustc` rejected (#79).
- `#[deps(..)]` no longer treats a path inside a string literal as a use of the module (#74).
- A handler (`impl Clock for ..`) and a `use` of an effect are now recognized when a `macro_rules!` of the program generates them; they were rejected before (#80).
- When two modules each define a `macro_rules!` with the same name, a call now resolves to the one in its own module, and `crate::a::say!()` to the one in `a`. Previously, the last definition in the program was used for both (#80).
- Code that a macro generates under a `#[cfg(..)]` that does not hold is no longer checked as if it were compiled, and `#[owns(..)]` now finds an entity that a macro generates (it was `E0406`) (#85).
- Code in the arguments of a macro call that a `#[cfg(..)]` excludes is no longer checked as if it were compiled: `println!("{}", { #[cfg(windows)] tick(); 1 })` needs the effect of `tick` on windows only. This applies in the body of a function, of a method and of a default method of a trait, and in the value of a `const` or a `static`. It does not apply to a macro of another crate, whose arguments are still checked in full: move the `#[cfg(..)]` out of the arguments (#92).
- A `#[linear(ghost)]` struct may hold a `PhantomData` of the standard library that a `use ..::*` imports, from another module of the program or from `std::marker`. It was rejected (`E0205`). A field whose type is an alias for its own type parameter (`type Same<T> = T;`) is now rejected also where the parameter has the name of a ghost or of `PhantomData`, and an `impl Clone` or `impl Copy` for such an alias is no longer rejected (`E0202`) where the parameter has the name of a `#[linear]` struct (#71).
- The type of a value that a body makes of a type declared in it is now known without an annotation (`let s = S;`, `S { .. }`, `S(..)`, `E::V`), so a method of the value is no longer mistaken for one of the same name elsewhere that allocates (`E0404`), has an effect (`E0101`), or discards an error (`E0408`) (#93).
- `#[seal_fields(..)]` no longer mistakes a type or a variant declared in a function body for a sealed struct of the same name, neither as an error (`E0412`) nor as a warning (`W0405`), and a `use` in a block no longer applies outside of that block (#93).
- `#[no_wildcard_match]` now tells enums of the same name apart by their declaration. An enum of another crate, such as `std::cmp::Ordering`, is no longer mistaken for one of the program (`E0410`), nor is a `const` of a body for a variant, and the message lists the variants of the enum that the `match` is on. `#[allow_wildcard_match]` on a function that matches on an enum of its body is no longer reported as unnecessary (`W0404`) (#93).
- `#[no_alloc]` now recognizes an `impl Clone` that a body has for a type of a module, and no longer rejects (`E0404`) a `.clone()` on a reference to a type of a module that does not implement `Clone`, which copies the reference (#94).
- A type parameter (`fn f<T>(t: &T)`) is no longer mistaken for a type of the same name in the module, whose clone may allocate (`E0404`) (#94).
- `#[no_alloc]` no longer mistakes a trait that a type or a trait of a body names for another trait of the same name: neither `std::iter::Iterator` for an `Iterator` of the program, nor `b::Mk` for `a::Mk` (`E0404`) (#93).
- `#[owns(..)]` no longer mistakes a type for an owned type because it has the same name (`E0405`, `E0406`), nor a function of the type, such as `Item::new(1)`, for its construction (`E0405`) (#90).
- An item that a call of a `macro_rules!` in a function body generates now shadows one of the same name in the module or in the standard library: a use of it is no longer rejected (`E0101`, `E0201`, `E0404`, `E0405`, `E0408`) for what the other one does. If `rsfx` cannot expand the call, a name that an item of it may have is no longer taken for that of an item outside the block (#88).
- A macro called in a function body that declares an item and calls itself, without end or more often than `rsfx` expands, no longer makes `rsfx` overflow its stack, also if the arguments change with each call (#88).
- An argument of a macro call in a body or in a contract is no longer checked if the macro drops it, passes it to `stringify!`, or puts it under a `#[cfg(..)]` that does not hold, nor for what a name in it means outside the macro if it means something else in the expansion. Such an argument was rejected for an effect (`E0101`, `E0107`, `E0204`), a grade (`E0301`), an allocation (`E0404`), or a `return`, `?` or `.await` while a `#[linear]` value is held (`E0201`, `E0203`) (#100).
- What a macro argument computes from a name that is a variable or an item of the macro now has the type that it has in the expansion: with `let $x = 5u32; $e`, the `x` of `m!(t, { let x = t; x + 1 })` is no longer a `#[linear]` value that is not consumed (`E0201`) because the `t` outside the macro is one. If that of the macro is linear, the message names its type (#100).
- A call with a capability in the arguments of `stringify!`, or of a macro that drops it, is no longer rewritten: `stringify!(put(1))` was the text `put(1, &*__eff_Store)` (#100).
- `#[no_contract]` on a trait method without a body, or on a function of an `extern` block, no longer fails with an error of `rustc`. It is not needed there, so it is `W0402`, and `E0407` if it is malformed or gives no reason (#110).
- `rsfx test` now works in a module that declares or imports a name of the standard library, such as `type Result<T> = ..` or an `Option` of its own. The checks of a contract no longer use an `assert!` that the program defines (#110).
- `rsfx test` now resolves a `type` before it treats a type as an `Option`, a `Result` or a `bool`. A `type Result = u32;` no longer fails with an error of `rustc`, and a `Result` under another name counts as one: in the return type of a constructor, and for the note "it returned `Err` in every case". A `#[property]` that returns a `bool` or an `Option<bool>` under another name, such as `type Holds = bool;` or `std::option::Option<bool>`, was only a `SMOKE` check and now fails when it returns `false` (#110).
- The built-in mocks of `Clock` and `Draw` are no longer used for a trait whose method returns a type of the program named `u64`, which failed with an error of `rustc` (#110).

## [0.3.0] - 2026-12-29

### Upgrading from 0.2

A program that 0.2 accepted may be refused now. These are the places that most often need a change; each is told in full below.

- `E0382` or `E0206` where a `#[linear]` struct is used after a pattern took it apart: write `token.id` to read a field and keep the value.
- `E0101` where the program has an `#[effect]` of its own named as one of `rsfx` (`Clock`, `Fs`, ...), and a function calls the standard library: write `with { std::Clock }`.
- `E0103` where a `with { .. }` or an alias names what is no effect, writes an effect with its path, or puts a mark on an alias: declare the effect, write its name alone, or move the mark into the alias.
- `E0114` where two `#[effect]`s have one name: give one of them another.
- `E0202` where a `#[linear]` struct has an `impl Clone` or `impl Copy`: take it out.
- `E0403` where a function under `#[require_contracts]` has only a contract that says nothing: write one that does, or `#[no_contract = "<reason>"]`.
- `rsfx check` can say something on success, too: a warning (`W04xx`) comes before the `OK`, and leaves the exit code at 0.

### Added

- `#[linear(ghost)]`, also with `or_error`: a linear struct that holds nothing at run time, such as the proof that a step was taken. `rsfx check` reports a field of it that is something at run time, and an `impl Drop`, by whatever name the trait or the struct has there (`E0205`) (#35, #51).
- `rsfx check` warns of a `#[linear(ghost)]` struct that can be made outside of its module (`W0407`), as it proves nothing then: it is seen there, and has no field that is not. Give it a private field. Nothing is said of a struct at the root of a crate, or of a plain `#[linear]` one (#63).
- `rsfx check` warns of a `requires`, `ensures` or `covers` that says nothing (`W0401`): it is always `true`, is `requires false`, or references no parameter, `self`, `const` generic, or `result`. Such a contract no longer satisfies `#[require_contracts]` (`E0403`) (#30).
- `#[no_contract = "<reason>"]` as the opt-out of a function or method from `#[require_contracts]` (`E0407`, `W0402`) (#30).
- `covers <expr>` beside `requires` and `ensures`: `rsfx test` fails (`UNCOVERED`) unless at least one case that passes meets it, and says how many did. It is no promise, so generated Rust and Verus leave it out (#33).
- `old(<expr>)` in an `ensures` or a `covers` is the value `<expr>` had before the call, such as `ensures *n == old(*n) + 1` of an `n: &mut u32`: for the check at run time, for `rsfx test`, and for Verus. It is found once, when the `requires` held, and what it speaks of needs no `Clone`. `E0414` reports one where there is no such value: in a `requires`, around `result` or another `old(..)`, around a name that the contract itself binds, or in a macro that cannot be read. An `old` of the program keeps its meaning. A function that takes an argument apart in its head and gives back a `&mut` is `E0113` if its contract has an `old(..)` of `rsfx` (#62).
- `#[no_swallow]` on a module, function, or method: `rsfx check` rejects what silently discards the error of a `Result` (`E0408`), with `#[allow_swallow = "<reason>"]` as the opt-out of a function or method (`E0409`, `W0403`) (#32).
- `#[no_wildcard_match]` on a module, function, or method: `rsfx check` rejects a catch-all `match` arm that hides variants of an enum of the program, and names them (`E0410`), with `#[allow_wildcard_match = "<reason>"]` as the opt-out of a function or method (`E0411`, `W0404`) (#34).
- `#[seal_fields(Type::field, ...)]` on a module: `rsfx check` rejects a use of the field of a value, or a pattern that looks at it, outside of that module (`E0412`), and warns where it cannot tell whose field it is (`W0405`). `E0413` reports an attribute that names no field of a struct, or one that another module seals (#36).
- `rsfx check` warns of code that is in no program (`W0406`), such as behind `#[cfg(all(unix, windows))]` (#54).
- `rsfx check` refuses a program of which the `#[cfg(..)]`s leave nothing that can be compiled on any target (`E0115`) (#54).
- `rsfx --version` (`-V`) says which version is installed.
- Each diagnostic in the output of `--json` has a `severity`, `error` or `warning`. With warnings alone, `ok` is `true` (#30).
- `rsfx check --json` and `rsfx verify --json` say in `looked` in how many ways the `#[cfg(..)]`s can go a program was looked at, of how many at most, and which were taken for no program (#54).

### Changed

- A `#[linear]` struct is used up where a pattern takes it apart (`let Token { id } = token;`), which the generated Rust moves to a variable first: rustc refuses to use `token` again (`E0382`), where it only copied what is bound. Write `token.id` to read a field and keep the value. This holds also where the pattern can fail or stands inside of another one (a `match` with a `_` arm, a tuple, `Some(Token { id })`), on the way on which it matched: the pattern receives the struct, and the body takes it apart (#35, #50). Where `rsfx` does not know that Rust would allow this, and that nothing is dropped sooner, the pattern stays as it is, and `rsfx check` refuses a second use itself (`E0206`), such as in the next round of a `while let`, after a `ref mut`, or after an assignment that takes it apart (`Token { id: n } = token;`), so programs that were accepted are refused; the page "Linear Resources & Protocols" of the documentation lists where it does not yet. `matches!(..)` and a pattern on an indexed place only look at a value. A name that an arm binds is only looked at in its guard: after `Some(n) if let Token { id } = n && id > 3`, `n` is still to be used. A function inside of a body that uses a parameter of its own no longer counts as a use of the variable of that name around it (#53). A closure that takes a linear struct of its surroundings apart so can be called once only (`FnOnce`). Where more conditions follow the pattern, the value is taken before they are asked (`if let Some(Token { id }) = token && id > 3 { .. } else { spend(token) }` is refused), while an arm whose guard does not hold has taken nothing.
- `rsfx test` says `SMOKE` rather than `PASS` of a function that ran without a panic but has nothing of substance to hold to, and counts the two apart (#30).
- Hold the names of the built-in effects, and of those `rsfx` gives to the standard library, in one place (#24).
- A name in `with { .. }`, in an effect alias or in `#[allow_effects(..)]` that is no effect and no alias is `E0103`, where it was taken for an effect of that name; declare it, as with `#[effect] trait Marked {}` (#42).
- `E0103` is also said of an effect with a path (`with { ports::Store }`), which is written by its name alone (`std::Clock` and the like, below, are the exception), and of a type parameter of an `impl` or a trait; one of the function is still an effect (#42).
- An `#[effect]` trait or struct with the name of a built-in effect, or of one `rsfx` gives to the standard library (`Console`, `Fs`, `Clock`, `Env`, ...), is an effect of the program and no longer stands for that one, and so is a type parameter of a function. With a `#[effect] trait Clock`, a function `with { Clock }` that calls `std::time::SystemTime::now()` is now `E0101`: call `Clock::now()`, or write `with { std::Clock }`. An `impl Clock for ..` calls the standard library as before. `#[allow_effects(Clock)]` then allows the `Clock` of the program alone; list `std::Clock` for the other. The forbidding rules (`E0102`, `E0204`, `E0404`) hold of both by the name. The generated parameter of an effect `Fs` or `Stm` is named as it is declared (`__eff_Fs`) (#64).
- `with { std::Clock }`, and the like for the other names of `rsfx`, is that effect of `rsfx`; it was `E0103`. Where nothing in the program has the name (an `#[effect]`, a type parameter of the function, or an alias that comes first), it is the same as `with { Clock }` (#64).
- In `{ .. }`, an effect of the program, or one `rsfx` gives to the standard library, comes before an alias of its name in a module that is not around the place (#42).
- A name that stands for two aliases of one path that are not written the same is `E0103`, where the later one won (#42).
- A mark (`mut`, `[1]`, `(A -> B)`) beside the name of an effect alias in `with { .. }`, in an effect alias or in `#[allow_effects(..)]` is `E0103`, where it was dropped; write it at the effects in the alias. `with { mut Store }` next to `type Store = { mut Store };` was accepted, as the alias comes first and has the `mut` itself: write `with { Store }` (#47).
- Two `#[effect]` declarations that have one name (`Fs` and `FS`, the names of one built-in effect, count as one) are `E0114`, which names both places and is all that `rsfx check` then says: in modules of two paths, written in these two ways, or saying something else in modules of one path. What was known of the later one won, and a program that was accepted so is refused (#48).
- Where a name needs a capability in one way the `#[cfg(..)]`s can go and none in another, or a struct that is `#[linear]` in one of them alone is taken apart, no one text of Rust fits: this is `E0105`, where Rust that does not compile was generated, or a `#[linear]` struct was not used up. Name the module under a `#[cfg(..)]` at the statement, or write the function once for each (#54).
- What is wrong only on a target for which a name of the program is missing is a warning, which names it: a crate for unix and windows says so with `#[cfg(not(any(unix, windows)))] compile_error!("..");` (#54).
- `E0413`, `E0106`, and the `E0103` of a `#[mock(..)]` are warnings where the name is missing in some of the ways the `#[cfg(..)]`s can go and there in others. An opt-out is said to be unnecessary (`W0402`, `W0403`, `W0404`) only where none of them needs it (#54).
- `rsfx verify` fails, and says in how many ways a proof was found, where the `#[cfg(..)]`s of a program can go so many ways that not every one is looked at. `rsfx emit-verus` prints a text for each of those that differ, behind a line that says where it is (#54).
- `rsfx verify` proves an `ensures` that speaks of a `&mut` argument or of `&mut self`, where it said `NOT COVERED`: the argument is what the body left behind it, as in the check at run time. It fails where such a contract does not hold (#62).
- With `--manifest-path`, take the `Cargo.lock` that stands beside the manifest of the workspace, or of a package in no workspace, rather than the nearest one above, and report it when it cannot be copied.
- `Cargo.toml` names the Rust that `rsfx` needs to be built, 1.95, so that an older `cargo` says so. It is the one that 0.2 needed, too.

### Fixed

- Take the name of a `#[linear] struct Proof;` in a pattern (`let Proof = proof;`) for what takes it apart, and not for a new variable that is lost (`E0201`) (#35).
- Report no `E0201` on the other way of a pattern that takes a struct apart in an `Option` or a `Result` (`if let Some(Token { id }) = token`) (#35).
- Settle the names of effects and aliases once, on the whole program: an alias of another file is found, one that more than one module has is said wherever it is written, an alias in an alias is opened to any depth from the module that declares it, one that leads back to itself is `E0103`, and `with a::Alias` is read (#42).
- Read a contract that calls something whose name ends in the word of a clause, such as `requires s.starts_with("a")` (#33).
- Report no `E0201` for a linear payload that is taken apart whole by a tuple, a reference, an or-pattern, or `x @ _` (`Some((a, b))`) (#34).
- Accept inner attributes (`#![allow(..)]`) at the start of the body of a function with `requires`, or of a trait method with `ensures`, and keep the inner doc comments behind them (#22).
- Let lint attributes, `#[target_feature]` and `#[track_caller]` hold for the body of a function with `ensures`, too, which stands in a generated function (#22).
- Show what Verus says in plain text, and its errors about no line, when `rsfx verify` fails (#23).
- With `--manifest-path`, accept dependencies and an edition that a package inherits from its workspace, a crate listed in both `[dependencies]` and `[dev-dependencies]`, `[dependencies.<name>]` tables, and names that contain `path` (#25).
- Say that a `#[mock(..)]` that cannot be read is malformed (`E0103`), where it was taken for a mock of nothing, and refuse one with type arguments (`#[mock(Clock<u8>)]`), which were dropped (#40).
- Report `E0202` for a `#[linear]` struct with an `impl Clone` or `impl Copy` of its own, and for a `derive` of either under another name that a `use` gives it (#51).
- Follow a `use` behind a `use ..::*` only where the glob, and every glob before it, can see it, also for a `use ..::*` inside of a function. A private `use` was followed as if it were public, so that a call was taken for one of another function, and an effect asked for that it does not need (`E0101`), among other places (#54).
- Look at a program once for each way its `#[cfg(..)]`s can go, on the targets that `rustc` knows and with each choice of the other predicates, where all of it was taken for one program. What is wrong in one of them is said with where it is (``where `unix` ``), whatever `rsfx` is run on; which of two `use`s of one name comes last makes no difference any more, and two modules, functions, types or methods that never are there together are no longer mixed up (#54).
- `rsfx verify` proves a program in each way its `#[cfg(..)]`s can go. It left them all out before, and said `VERIFIED` of a contract that does not hold on one of the platforms (#54).
- `rsfx test` takes what the `#[cfg(..)]`s leave on the machine it runs on, where the last of two `use`s of one name won and the test did not compile (#54).
- Put the `#[cfg(..)]` of a statement before what the generated Rust has ahead of it, too (#54).
- Follow each variable that gets a value by `(token, n) = ..`: a linear value that is overwritten so is `E0201`, where it was counted as used, and the new one has to be used (#53).
- Take `format_args!(..)` for what only looks at its arguments, as `format!(..)` does, and not for a use of a linear value (#53).

## [0.2.1] - 2026-12-27

### Fixed

- Keep `///` and `/** */` doc comments on the members of `impl` blocks in the Rust that `rsfx` generates, on the public function when a method has contracts (#16).
- Keep block doc comments (`/** */`, `/*! */`) on items and modules (#17).
- Keep inner doc comments at the start of an `impl` block, and report an error with its line, instead of dropping the text, for a doc comment there that documents nothing, an inner doc comment behind the members of an `impl` block or behind the outer doc comment of one, and an inner doc comment behind an attribute (#18).
- Put the inner doc comments of a function body ahead of the `assert!` of its `requires`, so that the generated Rust compiles (#19).
- Report `E0202` for a `#[linear]` struct only when it derives `Clone` or `Copy`, not when a doc comment uses either word.
- Leave no line of blanks where a mark of `rsfx` (`#[linear]`, `#[effect]`, `#[mock]`, `#[transition]`) was taken out.

## [0.2.0] - 2026-12-27

### Added

- `#[mock(Effect)]` handler wiring for `rsfx test`, skippable property inputs (`Option<bool>`), branch reachability reporting, and deduplicated `rsfx check` diagnostics alongside `rustc` type errors (#1, #3).
- Capability passing for generic `F: Fn` / `FnMut` / `FnOnce` closure parameters (inline bounds and `where` clauses) with automatic pure-closure adaptation (#5, #9).
- Support for `with { ... }` clauses on default methods (methods with a body) inside `#[effect] trait` definitions (#6, #10).
- Effect checking when tracked std I/O resource values (such as `&mut File`, `&mut TcpStream`, `&mut Command`) are passed to unknown/external functions or methods (#7, #11).
- `rsfx test` generator support for single-type-parameter `Result<T>` aliases (e.g. `anyhow::Result<T>`, `std::io::Result<T>`), `std::io::Error`, and shared-reference-returning functions (`&str`, `&[T]`, `&T`) (#8, #12).
- Hugo + Hextra documentation site under `site/` with direct example mounting and manual GitHub Pages deployment (#2, #4).

### Fixed

- Avoid emitting a blank line between outer `///` doc comments and `#[effect] trait` / `#[linear]` / `#[effect] struct` items (`clippy::empty_line_after_doc_comments`) while preserving exact source line mappings (#13, #14).

## [0.1.0] - 2026-12-27

### Added

- Initial public release of `rsfx`: Pure Rust-based compiler with typed effects (`#[effect]`, `with`, `using`), linear resources (`#[linear]`), graded/indexed protocols, module architecture contracts (`#[allow_effects]`, `#[deps]`, `#[owns]`, `#[no_alloc]`, `#[require_contracts]`), deterministic property-based testing (`rsfx test`), selective Verus lowering (`emit-verus` / `verify`), and Cargo `--manifest-path` integration.
