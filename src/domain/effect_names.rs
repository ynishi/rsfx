//! What a name in a `with`, in an `#[allow_effects(..)]` or in an effect alias stands for: an
//! effect or an alias. [`resolve`] settles all of them at once, on the whole program, so that the
//! file a name is written in makes no difference.
//!
//! ```text
//! name --> what is it? --+-- an effect (built in, `#[effect]`, a type parameter of the function)
//!                        +-- an alias --> the names in it, asked from where it is declared
//!                        |                (`E0103`, too, where a mark is written beside it)
//!                        +-- neither, or more than one --> `E0103`
//! ```
//!
//! # Where a name is looked for
//!
//! In a `{ .. }` (of a `with`, an alias or an `#[allow_effects(..)]`), the first of these:
//!
//! 1. A type parameter of the function; one of the `impl` or trait it is in is refused.
//! 2. With a path: the alias at that path from the root, or else from this module and those
//!    around it (`self::` and `super::` start from this module). A path that leads to an effect is
//!    refused, as an effect is written without one.
//! 3. Without a path: an alias of this module or of one around it; then an effect of the program,
//!    or one rsfx gives to the standard library; then the alias of another module, where one alone
//!    has the name.
//!
//! `with Name`, without braces, takes an alias alone. The body of an alias does not take the alias
//! itself for a name in it: `type Store = { mut Store };` holds the effect `Store`.
//!
//! # `E0103`
//!
//! A name that stands for nothing, or for more than one thing, is left out of its
//! [`EffectSet`] and kept with the [`Why`] of it, which says how to mend it.
//!
//! An alias takes no mark (`mut`, `[1]`, `(A -> B)`; `[*]` is none): the marks are written at the
//! effects in it. One written with a mark is known and opened, so that the effects in it are in the
//! set, and it is kept with its [`Why`] all the same.
//!
//! What a set with a name kept like this was meant to hold is not all known, so that something is
//! lacking in it is not said on top (`E0101`, `E0104`, `E0109`), and an `#[allow_effects(..)]` with
//! such a name is no ceiling (`E0401`).

use std::collections::{BTreeMap, BTreeSet};

use crate::domain::ast::{
    Effect, EffectSet, FnDecl, Given, Item, Program, UnresolvedEffect, Why, param_names,
};
use crate::domain::symbols::{parent, submodule};

/// Settles every name in a `with`, an `#[allow_effects(..)]` and an alias. Once, on the whole
/// program.
pub fn resolve(program: &mut Program) {
    let mut names = Names::default();
    names.collect(program, "");
    names.apply(program, "", &mut Expanded::new());
}

/// An alias, by its module and its name.
type Key = (String, String);

/// What each alias that was asked for stands for.
type Expanded = BTreeMap<Key, Read>;

struct Alias {
    key: Key,
    written: EffectSet,
    /// Its module declares it more than once, and not the same each time.
    twice: bool,
}

/// What a name stands for.
enum Named<'a> {
    Effect,
    Alias(&'a Alias),
    Unresolved(Why),
}

/// Where a name is written.
#[derive(Clone, Copy)]
struct Scope<'s> {
    module: &'s str,
    of_fn: &'s [String],
    of_block: &'s [String],
    /// The alias whose body is read.
    within: Option<&'s Key>,
}

impl<'s> Scope<'s> {
    fn of_module(module: &'s str) -> Self {
        Self {
            module,
            of_fn: &[],
            of_block: &[],
            within: None,
        }
    }
}

#[derive(Clone, Copy)]
enum Form {
    /// `{ Name }`.
    InBraces,
    /// `with Name`.
    Bare,
}

/// The effects of some names, and the names that are refused: those that gave none, and the aliases
/// written with a mark, whose effects are in all the same.
#[derive(Clone, Default)]
struct Read {
    effects: EffectSet,
    unresolved: Vec<UnresolvedEffect>,
}

impl Read {
    fn refuse(&mut self, name: &str, why: Why) {
        let name = name.to_string();
        let one = UnresolvedEffect { name, why };
        // It may be written in more than one `with` of a head.
        if !self.unresolved.contains(&one) {
            self.unresolved.push(one);
        }
    }
}

/// What [`Names::take`] did with an alias.
enum Taken {
    /// Its effects are in, as far as they are known.
    Opened,
    /// Refused as [`Why::Circular`].
    Circular,
}

#[derive(Default)]
struct Names {
    aliases: BTreeMap<Key, Alias>,
    /// The effects the program declares, by module and name.
    effects: BTreeSet<Key>,
    /// Some module of the program was not read: what has no name here may have one there.
    unread: bool,
}

impl Names {
    fn collect(&mut self, program: &Program, module: &str) {
        for item in &program.items {
            match item {
                Item::EffectAlias(decl) => {
                    let key = (module.to_string(), decl.name.clone());
                    self.aliases
                        .entry(key.clone())
                        .and_modify(|alias| alias.twice |= alias.written != decl.effects)
                        .or_insert_with(|| Alias {
                            key,
                            written: decl.effects.clone(),
                            twice: false,
                        });
                }
                Item::EffectTrait(decl) => {
                    self.effects.insert((module.to_string(), decl.name.clone()));
                }
                Item::EffectStruct(decl) => {
                    self.effects.insert((module.to_string(), decl.name.clone()));
                }
                Item::ModDecl { .. } => self.unread = true,
                Item::ModInline { name, program, .. } => {
                    self.collect(program, &submodule(module, name));
                }
                _ => {}
            }
        }
    }

    fn apply(&self, program: &mut Program, module: &str, expanded: &mut Expanded) {
        for item in &mut program.items {
            match item {
                Item::Function(func) => self.function(func, module, &[], expanded),
                Item::ImplBlock(block) => {
                    let of_block = impl_params(&block.header);
                    for method in &mut block.methods {
                        self.function(method, module, &of_block, expanded);
                    }
                }
                Item::EffectTrait(decl) => {
                    let of_block = trait_params(&decl.raw_trait);
                    for method in &mut decl.methods {
                        let of_fn = method.type_params();
                        let scope = Scope {
                            of_fn: &of_fn,
                            of_block: &of_block,
                            ..Scope::of_module(module)
                        };
                        let read = self.with_clauses(
                            &method.effects,
                            &mut method.effect_aliases,
                            &scope,
                            expanded,
                        );
                        method.effects = read.effects;
                        method.unresolved = read.unresolved;
                    }
                }
                Item::EffectAlias(decl) => {
                    let key = (module.to_string(), decl.name.clone());
                    let scope = Scope {
                        within: Some(&key),
                        ..Scope::of_module(module)
                    };
                    let read = self.in_braces(&decl.effects, &scope, expanded);
                    decl.effects = read.effects;
                    decl.unresolved = read.unresolved;
                }
                Item::ModInline {
                    name,
                    contract,
                    program,
                    ..
                } => {
                    let child = submodule(module, name);
                    if let Some(allow) = &contract.allow_effects {
                        let read = self.in_braces(allow, &Scope::of_module(&child), expanded);
                        // A ceiling that is not all known is none; that of the parent holds.
                        contract.allow_effects = read.unresolved.is_empty().then_some(read.effects);
                        contract.unresolved = read.unresolved;
                    }
                    self.apply(program, &child, expanded);
                }
                _ => {}
            }
        }
    }

    fn function(
        &self,
        func: &mut FnDecl,
        module: &str,
        of_block: &[String],
        expanded: &mut Expanded,
    ) {
        let of_fn = func.type_params();
        let scope = Scope {
            of_fn: &of_fn,
            of_block,
            ..Scope::of_module(module)
        };
        let read = self.with_clauses(&func.effects, &mut func.effect_aliases, &scope, expanded);
        func.effects = read.effects;
        func.unresolved = read.unresolved;
    }

    /// Every `with` of one head: the names in braces, and those without.
    fn with_clauses(
        &self,
        in_braces: &EffectSet,
        bare: &mut Vec<String>,
        scope: &Scope<'_>,
        expanded: &mut Expanded,
    ) -> Read {
        let mut read = self.in_braces(in_braces, scope, expanded);
        for name in bare.drain(..) {
            match self.named(&name, scope, Form::Bare) {
                // Without braces there is no place for a mark.
                Named::Alias(alias) => {
                    self.take(alias, &name, scope.within, &mut read, expanded);
                }
                Named::Effect => read.refuse(&name, Why::NotAnAlias),
                Named::Unresolved(why) => read.refuse(&name, why),
            }
        }
        read
    }

    fn in_braces(&self, written: &EffectSet, scope: &Scope<'_>, expanded: &mut Expanded) -> Read {
        let mut read = Read::default();
        for spec in written.specs() {
            let Effect::Custom(name) = &spec.effect else {
                read.effects.insert_spec(spec.clone());
                continue;
            };
            match self.named(name, scope, Form::InBraces) {
                Named::Effect => read.effects.insert_spec(spec.clone()),
                Named::Alias(alias) => {
                    let taken = self.take(alias, name, scope.within, &mut read, expanded);
                    // What is written beside an alias would not be held to. One that cannot be
                    // opened says that alone.
                    if let (Taken::Opened, Some(marks)) = (taken, spec.marks()) {
                        read.refuse(name, Why::Marked(marks));
                    }
                }
                Named::Unresolved(why) => read.refuse(name, why),
            }
        }
        read
    }

    /// Add what an alias stands for, which `name` says in the body of `within`.
    fn take(
        &self,
        alias: &Alias,
        name: &str,
        within: Option<&Key>,
        read: &mut Read,
        expanded: &mut Expanded,
    ) -> Taken {
        if within.is_some_and(|within| self.reaches(&alias.key, within)) {
            read.refuse(name, Why::Circular);
            return Taken::Circular;
        }
        // It does not lead back to where it is asked from, so this comes to an end.
        let of_it = match expanded.get(&alias.key) {
            Some(known) => known.clone(),
            None => {
                let scope = Scope {
                    within: Some(&alias.key),
                    ..Scope::of_module(&alias.key.0)
                };
                let found = self.in_braces(&alias.written, &scope, expanded);
                expanded.insert(alias.key.clone(), found.clone());
                found
            }
        };
        read.effects.extend_from(&of_it.effects);
        if !of_it.unresolved.is_empty() {
            read.refuse(name, Why::SaidElsewhere);
        }
        Taken::Opened
    }

    /// Whether the names of the alias `from` lead to the alias `to`, however many are between.
    fn reaches(&self, from: &Key, to: &Key) -> bool {
        let mut seen = BTreeSet::new();
        let mut open = vec![from];
        while let Some(key) = open.pop() {
            if key == to {
                return true;
            }
            if !seen.insert(key) {
                continue;
            }
            let Some(alias) = self.aliases.get(key) else {
                continue;
            };
            let scope = Scope {
                within: Some(key),
                ..Scope::of_module(&key.0)
            };
            for effect in alias.written.iter() {
                let Effect::Custom(name) = effect else {
                    continue;
                };
                if let Named::Alias(next) = self.named(name, &scope, Form::InBraces) {
                    open.push(&next.key);
                }
            }
        }
        false
    }

    /// The one place that says what a name is.
    fn named(&self, name: &str, scope: &Scope<'_>, form: Form) -> Named<'_> {
        if name.contains('<') {
            return Named::Unresolved(Why::TypeArguments);
        }
        if let Form::InBraces = form {
            if scope.of_fn.iter().any(|param| param == name) {
                return Named::Effect;
            }
            if scope.of_block.iter().any(|param| param == name) {
                return Named::Unresolved(Why::ParamOfBlock);
            }
        }
        if let Some(found) = self.found(name, scope, form) {
            return found;
        }
        if self.unread {
            return Named::Unresolved(Why::SaidElsewhere);
        }
        // Nothing but the alias itself has the name (`type A = { A };`).
        let anywhere = Scope {
            within: None,
            ..*scope
        };
        let is_itself = scope.within.is_some() && self.found(name, &anywhere, form).is_some();
        Named::Unresolved(if is_itself {
            Why::Circular
        } else {
            Why::Unknown
        })
    }

    fn found(&self, name: &str, scope: &Scope<'_>, form: Form) -> Option<Named<'_>> {
        match name.rsplit_once("::") {
            Some((prefix, short)) => self.at_path(prefix, short, scope, form),
            None => self.by_name(name, scope, form),
        }
    }

    fn at_path(
        &self,
        prefix: &str,
        short: &str,
        scope: &Scope<'_>,
        form: Form,
    ) -> Option<Named<'_>> {
        let modules = modules_at(prefix, scope.module);
        let alias = modules
            .iter()
            .find_map(|module| self.alias_at(module, short, scope.within));
        if let Some(alias) = alias {
            return Some(said_by(alias));
        }
        let is_effect = modules
            .iter()
            .any(|module| self.effects.contains(&(module.clone(), short.to_string())));
        is_effect.then(|| {
            Named::Unresolved(match form {
                Form::InBraces => Why::PathToEffect(short.to_string()),
                Form::Bare => Why::NotAnAlias,
            })
        })
    }

    fn by_name(&self, name: &str, scope: &Scope<'_>, form: Form) -> Option<Named<'_>> {
        let around =
            outward(scope.module).find_map(|module| self.alias_at(module, name, scope.within));
        if let Some(alias) = around {
            return Some(said_by(alias));
        }
        let is_effect = Given::from_name(name).is_some()
            || self.effects.iter().any(|(_, effect)| effect == name);
        if let Form::InBraces = form
            && is_effect
        {
            return Some(Named::Effect);
        }
        // By their keys, so by their modules.
        let others: Vec<&Alias> = self
            .aliases
            .values()
            .filter(|alias| alias.key.1 == name && scope.within != Some(&alias.key))
            .collect();
        match others.as_slice() {
            [] => {}
            [alias] => return Some(said_by(alias)),
            many => {
                let modules = many.iter().map(|alias| alias.key.0.clone()).collect();
                return Some(Named::Unresolved(Why::Ambiguous(modules)));
            }
        }
        if self.unread {
            return None;
        }
        let is_built_in = !matches!(Effect::parse(name), Effect::Custom(_));
        let is_param = scope.of_fn.iter().any(|param| param == name);
        (is_effect || is_built_in || is_param).then_some(Named::Unresolved(Why::NotAnAlias))
    }

    fn alias_at(&self, module: &str, name: &str, within: Option<&Key>) -> Option<&Alias> {
        let alias = self.aliases.get(&(module.to_string(), name.to_string()))?;
        (within != Some(&alias.key)).then_some(alias)
    }
}

fn said_by(alias: &Alias) -> Named<'_> {
    if alias.twice {
        let path = submodule(&alias.key.0, &alias.key.1);
        Named::Unresolved(Why::Twice(path))
    } else {
        Named::Alias(alias)
    }
}

/// A module and those around it, up to the root (`""`).
fn outward(module: &str) -> impl Iterator<Item = &str> {
    std::iter::successors(Some(module), |at| (!at.is_empty()).then(|| parent(at)))
}

/// The modules the path `prefix` may lead to from the module `from`, the first to be looked in
/// first.
fn modules_at(prefix: &str, from: &str) -> Vec<String> {
    if prefix == "crate" {
        return vec![String::new()];
    }
    if let Some(path) = prefix.strip_prefix("crate::") {
        return vec![path.to_string()];
    }
    let mut segments = prefix.split("::").peekable();
    if matches!(segments.peek(), Some(&("self" | "super"))) {
        let mut at = from.to_string();
        while let Some(&segment) = segments.peek() {
            match segment {
                "self" => {}
                "super" if !at.is_empty() => at = parent(&at).to_string(),
                "super" => return Vec::new(),
                _ => break,
            }
            segments.next();
        }
        return vec![segments.fold(at, |at, segment| submodule(&at, segment))];
    }
    let below = outward(from)
        .filter(|module| !module.is_empty())
        .map(|module| submodule(module, prefix));
    std::iter::once(prefix.to_string()).chain(below).collect()
}

/// The type parameters of the header of an `impl`.
fn impl_params(header: &str) -> Vec<String> {
    // One that cannot be read is said by rustc.
    syn::parse_str::<syn::ItemImpl>(&format!("{header} {{}}"))
        .map(|read| param_names(&read.generics))
        .unwrap_or_default()
}

/// The type parameters of an `#[effect] trait`.
fn trait_params(raw_trait: &str) -> Vec<String> {
    syn::parse_str::<syn::ItemTrait>(raw_trait)
        .map(|read| param_names(&read.generics))
        .unwrap_or_default()
}

#[cfg(test)]
mod tests {
    use crate::domain::effect_check::check_effects;
    use crate::domain::parser::parse_program;

    /// What `check_effects` says, as `code line: message`.
    fn said(source: &str) -> Vec<String> {
        check_effects(&parse_program(source).unwrap())
            .iter()
            .map(|one| format!("{} {}: {}", one.code, one.line, one.message))
            .collect()
    }

    /// The one thing said of a program, which starts with `start` and holds `part`.
    fn one(source: &str, start: &str, part: &str) {
        let said = said(source);
        assert_eq!(said.len(), 1, "{source}\n{said:#?}");
        assert!(
            said[0].starts_with(start) && said[0].contains(part),
            "{source}\n{said:#?}"
        );
    }

    fn accepted(source: &str) {
        assert_eq!(said(source), Vec::<String>::new(), "{source}");
    }

    const TWO: &str =
        "mod a { pub type IoSet = { Console }; }\nmod b { pub type IoSet = { Console }; }\n";

    #[test]
    fn a_name_two_modules_have_is_said_wherever_it_is_written() {
        let both = "which is an alias of `a`, `b`: write its path, such as `a::IoSet`";
        for (user, head) in [
            (
                "fn f() with IoSet {}",
                "function `f` names `IoSet` in its `with`, ",
            ),
            (
                "fn f() with { IoSet } {}",
                "function `f` names `IoSet` in its `with`, ",
            ),
            (
                "#[allow_effects(IoSet)]\nmod c {}",
                "module `c` names `IoSet` in `#[allow_effects(..)]`, ",
            ),
            (
                "type Mine = { IoSet };",
                "effect alias `Mine` names `IoSet`, ",
            ),
            (
                "#[effect]\ntrait T { fn m(&self) with IoSet; }",
                "operation `T::m` names `IoSet` in its `with`, ",
            ),
        ] {
            let said = said(&format!("{TWO}{user}\n"));
            assert_eq!(said.len(), 1, "{user}: {said:#?}");
            assert!(
                said[0].starts_with("E0103 ") && said[0].ends_with(&format!("{head}{both}")),
                "{user}: {said:#?}"
            );
        }
        let third = "mod c { pub type IoSet = { Console }; }\nfn f() with IoSet {}\n";
        one(
            &format!("{TWO}{third}"),
            "E0103 4: ",
            "which is an alias of `a`, `b`, `c`: ",
        );
    }

    #[test]
    fn a_name_that_nothing_has_is_no_effect() {
        let unknown = "which is no effect and no alias: declare it with `#[effect]`, or as `type Clokc = { .. };`";
        for user in [
            "fn f() with { Clokc } {}",
            "fn f() with Clokc {}",
            "#[allow_effects(Clokc)]\nmod c {}",
        ] {
            one(user, "E0103 ", unknown);
        }
        // Who calls it is asked for nothing on its account, and neither is its body.
        one(
            "fn f() with { Marked } { println!(\"x\"); }\nfn g() with {} { f() }\n",
            "E0103 1: ",
            "names `Marked`",
        );
        one(
            "#[effect]\ntrait Clock { fn now(&self) -> u64; }\ntype A = { Clokc };\nfn f() with A { Clock::now(); }\n",
            "E0103 3: ",
            "effect alias `A` names `Clokc`, ",
        );
    }

    #[test]
    fn an_alias_of_the_module_or_of_one_around_it_comes_before_another() {
        accepted(
            "mod a {\n    type P = { Console };\n    fn own() with P { println!(\"x\"); }\n    mod b {\n        fn parents() with { P } { println!(\"x\"); }\n    }\n}\nmod z { pub type P = { Clock }; }\n",
        );
    }

    #[test]
    fn an_alias_is_found_by_its_path() {
        accepted("type Root = { Console };\nfn f() with { crate::Root } { println!(\"x\"); }\n");
        accepted(
            "mod a {\n    mod in_a { pub type Deep = { Console }; }\n    pub fn f() with { in_a::Deep } { println!(\"x\"); }\n}\n",
        );
        for path in ["a::P", "crate::a::P"] {
            accepted(&format!(
                "mod a {{ pub type P = {{ Console }}; }}\nfn f() with {path} {{ println!(\"x\"); }}\nfn g() with {{ {path} }} {{ println!(\"x\"); }}\n"
            ));
        }
        accepted(
            "mod a {\n    pub type P = { Console };\n    mod b {\n        fn f() with super::P { println!(\"x\"); }\n        fn g() with { self::Q } { println!(\"x\"); }\n        type Q = { Console };\n    }\n}\n",
        );
        // Nothing is above the root.
        one(
            "type Root = { Console };\nmod a { fn f() with super::super::Root {} }\n",
            "E0103 2: ",
            "which is no effect and no alias",
        );
        // The path from the root is taken first.
        accepted(
            "mod a { pub type P = { Console }; }\nmod b {\n    mod a { pub type P = { Clock }; }\n    pub fn f() with a::P { println!(\"x\"); }\n}\n",
        );
    }

    #[test]
    fn a_path_does_not_end_the_head() {
        let source = "mod a { pub type P = { Console }; }\n";
        for head in [
            "with a::P",
            "with a::P requires x > 0",
            "with a::P with a::P",
            "with a :: P requires x > 0 with { Clock }",
            "with { a :: P }",
        ] {
            accepted(&format!(
                "{source}fn f(x: u64) -> u64 {head} {{ println!(\"x\"); x }}\n"
            ));
        }
    }

    #[test]
    fn an_alias_in_an_alias_is_opened_from_where_it_is_declared() {
        accepted(
            "type A = { B };\ntype B = { C };\ntype C = { D };\ntype D = { Console };\nfn f() with A { println!(\"x\"); }\n",
        );
        accepted(
            "mod a {\n    type Inner = { Console };\n    pub type Outer = { Inner };\n}\nmod b { type Inner = { Clock }; }\nfn f() with a::Outer { println!(\"x\"); }\n",
        );
    }

    #[test]
    fn a_circle_of_aliases_is_said_in_each_of_it() {
        let source = "type A = { B };\ntype B = { A };\ntype C = { A };\nfn f() with C { println!(\"x\"); }\n";
        let said = said(source);
        assert_eq!(said.len(), 2, "{said:#?}");
        let circle =
            "which is an alias that leads back to the one it stands in: take it out of one of them";
        assert_eq!(
            said,
            [
                format!("E0103 1: effect alias `A` names `B`, {circle}"),
                format!("E0103 2: effect alias `B` names `A`, {circle}"),
            ]
        );
        one("type A = { A };\n", "E0103 1: ", circle);
        let four =
            self::said("type A = { B };\ntype B = { C };\ntype C = { D };\ntype D = { A };\n");
        assert!(
            four.len() == 4 && four.iter().all(|said| said.ends_with(circle)),
            "{four:#?}"
        );
        one(
            "mod a { pub type P = { crate::a::P }; }\n",
            "E0103 1: ",
            circle,
        );
    }

    #[test]
    fn an_alias_declared_twice_is_one_only_where_it_is_the_same() {
        let user = "fn f() with os::P { println!(\"x\"); }\n";
        let split = |other: &str| {
            format!(
                "#[cfg(unix)]\nmod os {{ pub type P = {{ Console }}; }}\n#[cfg(not(unix))]\nmod os {{ pub type P = {{ {other} }}; }}\n{user}"
            )
        };
        accepted(&split("Console"));
        let twice = "which is declared more than once, as `os::P`, and not the same each time: keep one of them";
        one(&split("Clock"), "E0103 5: ", twice);
        one(
            "type A = { Console };\ntype A = { Clock };\nfn f() with A { println!(\"x\"); }\n",
            "E0103 3: ",
            "as `A`, and not the same each time",
        );
    }

    #[test]
    fn an_effect_is_one_though_another_module_has_an_alias_of_its_name() {
        let ports = "mod a { #[effect] pub trait Store { fn put(&mut self); } }\nmod b { pub type Store = { Console }; }\n";
        accepted(&format!(
            "{ports}mod c {{\n    use crate::a::Store;\n    pub fn f() with {{ mut Store }} {{ Store::put(); }}\n}}\n"
        ));
        // Without braces, only an alias is meant.
        accepted(&format!(
            "{ports}fn f() with Store {{ println!(\"x\"); }}\n"
        ));
        accepted(
            "#[effect]\ntrait Store { fn put(&mut self); }\ntype Store = { mut Store };\nfn f() with Store { Store::put(); }\n",
        );
    }

    #[test]
    fn what_rsfx_gives_and_type_parameters_are_effects() {
        accepted("fn f() with { Env, Process, Thread, Random, Static, Ffi } {}\n");
        // They come before an alias of another module, too.
        one(
            "mod a { pub type Process = { Console }; }\nfn f() with { Process } { println!(\"x\"); }\n",
            "E0101 2: ",
            "requiring effect `Console`",
        );
        one(
            "#[effect]\ntrait Tx { fn go(&self); }\nfn run<E: Tx>(e: &E) with E {}\n",
            "E0103 3: ",
            "which is an effect, and no alias: write it as `with { E }`",
        );
        accepted("#[effect]\ntrait Tx { fn go(&self); }\nfn run<E: Tx>(e: &E) with { E } {}\n");
        accepted(
            "#[effect]\ntrait Tx { fn go(&self) -> u64; }\n#[effect]\ntrait Runner {\n    fn run<E: Tx>(&self, e: &E) -> u64 with { E } { e.go() }\n    fn ask<E: Tx>(&self, e: &E) -> u64 with { E };\n}\n",
        );
        one(
            "#[effect]\ntrait Tx { fn go(&self); }\n#[effect]\ntrait Runner<E: Tx> { fn run(&self, e: &E) with { E }; }\n",
            "E0103 4: ",
            "which is a type parameter of the `impl` or trait it is in: ",
        );
    }

    #[test]
    fn an_effect_is_no_alias_and_takes_no_path() {
        let store = "mod ports { #[effect] pub trait Store { fn put(&self); } }\n";
        let bare = "which is an effect, and no alias: write it as `with { Store }`";
        one(
            &format!("{store}fn f() with Store {{}}\n"),
            "E0103 2: ",
            bare,
        );
        one(
            &format!("{store}fn f() with ports::Store {{}}\n"),
            "E0103 2: ",
            bare,
        );
        one(
            "fn f() with Console {}\n",
            "E0103 1: ",
            "`with { Console }`",
        );
        one(
            &format!("{store}fn f() with {{ ports::Store }} {{}}\n"),
            "E0103 2: ",
            "which is an effect: write it as `Store`, without its path (`use` brings it here)",
        );
        one(
            "struct W<T>(T);\nimpl<T> W<T> {\n    fn f(&self) with { T } {}\n}\n",
            "E0103 3: ",
            "which is a type parameter of the `impl` or trait it is in: only one of the function can be an effect",
        );
    }

    #[test]
    fn neither_an_effect_nor_an_alias_takes_type_arguments() {
        one(
            "#[effect]\ntrait Store<T> { fn put(&self, t: T); }\nfn f() with { Store<u64> } {}\n",
            "E0103 3: ",
            "names `Store<u64>` in its `with`, which has type arguments: neither an effect nor an alias takes any",
        );
    }

    #[test]
    fn a_with_that_is_not_all_known_is_not_said_twice() {
        one("fn f() with { Clokc } with Clokc {}\n", "E0103 1: ", "");
        one(
            "#[effect]\ntrait Store { fn put(&mut self); }\nmod a { pub type Io = { mut Store }; }\nmod b { pub type Io = { Console }; }\nfn f() with { Store, Io } { Store::put(); }\n",
            "E0103 5: ",
            "`Io`",
        );
        one(
            "fn f() with { Clokc } { println!(\"x\"); }\n",
            "E0103 1: ",
            "function `f`",
        );
        let log = "struct X;\n#[effect]\ntrait Log { fn put(&self) with { Console }; }\n";
        one(
            &format!("{log}impl Log for X {{\n    fn put(&self) with {{ Clokc }} {{}}\n}}\n"),
            "E0103 5: ",
            "function `put`",
        );
        one(
            "struct X;\n#[effect]\ntrait Log { fn put(&self) with { Clokc }; }\nimpl Log for X {\n    fn put(&self) with { Console } {}\n}\n",
            "E0103 3: ",
            "operation `Log::put`",
        );
        one(
            "#[effect]\ntrait Log { fn put(&self) with { Clokc } { println!(\"x\"); } }\n",
            "E0103 2: ",
            "operation `Log::put`",
        );
    }

    #[test]
    fn a_ceiling_that_is_not_all_known_leaves_that_of_the_parent() {
        let said = said(
            "#[allow_effects()]\nmod outer {\n    #[allow_effects(Clokc)]\n    mod inner {\n        pub fn f() with { Console } { println!(\"x\"); }\n    }\n}\n",
        );
        assert_eq!(said.len(), 2, "{said:#?}");
        assert!(said[0].starts_with("E0103 3: "), "{said:#?}");
        assert!(said[1].starts_with("E0401 5: "), "{said:#?}");
    }

    #[test]
    fn a_module_that_was_not_read_may_have_the_name() {
        accepted("mod gone;\nfn f() with { Clokc } { println!(\"x\"); }\n");
        accepted("mod gone;\ntype Store = { mut Store };\nfn f() with Store {}\n");
        accepted(
            "mod gone;\n#[effect]\ntrait Store { fn put(&mut self); }\nfn f() with Store { Store::put(); }\n",
        );
    }
}
