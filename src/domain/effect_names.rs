//! Name resolution for effects and effect aliases: a name in a `with`, an `#[allow_effects(..)]`
//! or an effect alias resolves to an effect or to an alias. [`resolve`] resolves all of them in one
//! pass over the whole program, so the result does not depend on the file a name is written in.
//!
//! ```text
//! name --> resolves to? --+-- an effect (built-in, `#[effect]`, a type parameter of the function)
//!                         +-- an alias --> its names, resolved where the alias is declared
//!                         |                (also `E0103` if it is written with a modifier)
//!                         +-- nothing, or more than one --> `E0103`
//! ```
//!
//! # Lookup order
//!
//! In a `{ .. }` (of a `with`, an alias or an `#[allow_effects(..)]`), the first match wins:
//!
//! 1. A type parameter of the function.
//! 2. The name of a built-in effect: the `#[effect]` of the program with that name, wherever it is
//!    declared, or else the built-in effect. `FS` and `Fs` count as the same name.
//! 3. A type parameter of the enclosing `impl` or trait is rejected.
//! 4. With a path: the alias at that path from the root, or else from this module and its
//!    ancestors (`self::` and `super::` start from this module). A path that resolves to an effect
//!    is rejected, as an effect is written without a path. If there is neither, `std::Name` is the
//!    built-in effect of that name, or the effect rsfx assigns to the standard library.
//! 5. Without a path: an alias of this module or of an ancestor; then an effect of the program,
//!    or an effect rsfx assigns to the standard library; then the alias of another module, if
//!    exactly one module has one with the name.
//!
//! `with Name`, without braces, accepts only an alias. Inside the body of an alias, its own name
//! does not resolve to itself: `type Store = { mut Store };` contains the effect `Store`.
//!
//! # Two effects with the same name
//!
//! ```text
//! #[effect] trait Clock --> the one of the program <-- `with { Clock }`, `using Clock = ..`
//! the standard library  --> the one of rsfx        <-- `SystemTime::now()`
//!                                                      `with { std::Clock }`
//! ```
//!
//! Neither one satisfies the other. If nothing in the program has the name (an effect, a type
//! parameter of the function, or an alias that takes precedence), `with { Clock }` and
//! `with { std::Clock }` are equivalent. Diagnostics write an effect of rsfx whose name is shadowed
//! as `std::Clock`. [`Program::shadowed_effects`] records the effects whose name an `#[effect]` of the program
//! has. A type parameter is in scope only in its function, so it is not recorded there:
//! [`Symbols::shadowing`](crate::domain::symbols::Symbols::shadowing) checks those of each function.
//!
//! # [`E0103`](crate::domain::code::RsfxCode::E0103)
//!
//! A name that does not resolve, or is ambiguous, is left out of its [`EffectSet`] and recorded
//! with its [`Why`], whose message says how to fix it.
//!
//! An alias takes no modifiers (`mut`, `[1]`, `(A -> B)`; `[*]` is not one): they are written on
//! the effects in it. An alias written with a modifier is still expanded, so that its effects are
//! in the set, and it is also recorded with its [`Why`].
//!
//! A set with a recorded name is incomplete. So rsfx reports no missing effect for it
//! ([`E0101`](crate::domain::code::RsfxCode::E0101),
//! [`E0104`](crate::domain::code::RsfxCode::E0104),
//! [`E0109`](crate::domain::code::RsfxCode::E0109)), and an `#[allow_effects(..)]` with such a
//! name sets no ceiling ([`E0401`](crate::domain::code::RsfxCode::E0401)).

use std::collections::{BTreeMap, BTreeSet};

use crate::domain::ast::{
    AliasUse, Effect, EffectSet, EffectSpec, FnDecl, ImplicitEffect, Item, Program,
    UnresolvedEffect, Why, param_names,
};
use crate::domain::symbols::{parent, submodule};
use crate::domain::word::{Word, path_key};

/// Resolves every name in a `with`, an `#[allow_effects(..)]` and an alias, and records in
/// [`Program::shadowed_effects`] the effects of rsfx whose names the program declares. Call it once, on the
/// whole program.
pub fn resolve(program: &mut Program) {
    let mut names = Resolver::default();
    names.collect(program, "");
    names.apply(program, "", &mut AliasCache::new());
    program.shadowed_effects = names.shadowed_effects();
}

/// Returns the declared effect that a written name refers to: the one spelled the same, or else
/// one that names the same built-in effect (`FS` for `Fs`).
pub fn declared_as<'a>(
    name: &str,
    declared: impl Iterator<Item = &'a str> + Clone,
) -> Option<&'a str> {
    let parsed = Effect::parse(name);
    let word = Word::from_source(name);
    let exact = declared.clone().find(|one| word == Word::from_source(one));
    exact.or_else(|| declared.clone().find(|one| Effect::parse(one) == parsed))
}

/// A module and a name.
type Key = (String, Word);

/// The expansion of each alias that was requested.
type AliasCache = BTreeMap<Key, Resolved>;

struct Alias {
    key: Key,
    written: EffectSet,
    /// Its module declares it more than once, with different definitions.
    is_duplicate: bool,
}

/// What a name resolves to.
enum Resolution<'a> {
    Effect(Effect),
    Alias(&'a Alias),
    Unresolved(Why),
}

/// The scope a name is resolved in.
#[derive(Clone, Copy)]
struct Scope<'s> {
    module: &'s str,
    fn_params: &'s [Word],
    block_params: &'s [Word],
    /// The alias whose body is being resolved.
    alias_body: Option<&'s Key>,
}

impl<'s> Scope<'s> {
    fn of_module(module: &'s str) -> Self {
        Self {
            module,
            fn_params: &[],
            block_params: &[],
            alias_body: None,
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

/// The effects that some names resolve to, and the rejected names: those that do not resolve, and
/// the aliases written with a modifier, whose effects are still included.
#[derive(Clone, Default)]
struct Resolved {
    effects: EffectSet,
    unresolved: Vec<UnresolvedEffect>,
    /// The names written here (not those inside the aliases they expand) that have a path and
    /// resolve to an alias.
    alias_uses: Vec<AliasUse>,
}

impl Resolved {
    fn record_alias_use(&mut self, name: &str, alias: &Alias) {
        if !name.contains("::") {
            return;
        }
        let one = AliasUse {
            written: name.to_string(),
            module: alias.key.0.clone(),
        };
        if !self.alias_uses.contains(&one) {
            self.alias_uses.push(one);
        }
    }

    fn reject(&mut self, name: &str, why: Why) {
        let name = Word::from_source(name);
        let one = UnresolvedEffect { name, why };
        // It may be written in more than one `with` of a signature.
        if !self.unresolved.contains(&one) {
            self.unresolved.push(one);
        }
    }
}

/// The outcome of [`Resolver::expand_alias`].
enum Expansion {
    /// The effects of the alias were added, as far as they are known.
    Expanded,
    /// Rejected as [`Why::Circular`].
    Circular,
}

#[derive(Default)]
struct Resolver {
    aliases: BTreeMap<Key, Alias>,
    /// The effects the program declares, by module and name.
    effects: BTreeSet<Key>,
    /// Some module of the program was not read: a name not found here may be declared there.
    has_unread_modules: bool,
}

impl Resolver {
    fn collect(&mut self, program: &Program, module: &str) {
        for item in &program.items {
            match item {
                Item::EffectAlias(decl) => {
                    let key = (module.to_string(), decl.name.clone());
                    self.aliases
                        .entry(key.clone())
                        .and_modify(|alias| alias.is_duplicate |= alias.written != decl.effects)
                        .or_insert_with(|| Alias {
                            key,
                            written: decl.effects.clone(),
                            is_duplicate: false,
                        });
                }
                Item::EffectTrait(decl) => {
                    self.effects.insert((module.to_string(), decl.name.clone()));
                }
                Item::EffectStruct(decl) => {
                    self.effects.insert((module.to_string(), decl.name.clone()));
                }
                Item::ModDecl { .. } => self.has_unread_modules = true,
                Item::ModInline { name, program, .. } => {
                    self.collect(program, &submodule(module, name.key()));
                }
                _ => {}
            }
        }
    }

    /// The names of the effects the program declares.
    fn declared(&self) -> impl Iterator<Item = &str> + Clone {
        self.effects.iter().map(|(_, name)| name.written())
    }

    /// Returns the effects of rsfx whose name a declared effect has, each with that name.
    fn shadowed_effects(&self) -> BTreeMap<Effect, Word> {
        let mut taken = BTreeMap::new();
        for name in self.declared() {
            if let Some(of_rsfx) = Effect::of_rsfx(Word::from_source(name).key()) {
                taken
                    .entry(of_rsfx)
                    .or_insert_with(|| Word::from_source(name));
            }
        }
        taken
    }

    fn apply(&self, program: &mut Program, module: &str, cache: &mut AliasCache) {
        for item in &mut program.items {
            match item {
                Item::Function(func) => self.function(func, module, &[], cache),
                Item::ImplBlock(block) => {
                    let block_params = impl_params(&block.header);
                    for method in &mut block.methods {
                        self.function(method, module, &block_params, cache);
                    }
                }
                Item::EffectTrait(decl) => {
                    let block_params = trait_params(&decl.raw_trait);
                    for method in &mut decl.methods {
                        let fn_params = method.type_params();
                        let scope = Scope {
                            fn_params: &fn_params,
                            block_params: &block_params,
                            ..Scope::of_module(module)
                        };
                        let resolved = self.with_clauses(
                            &method.effects,
                            &mut method.effect_aliases,
                            &scope,
                            cache,
                        );
                        method.effects = resolved.effects;
                        method.unresolved = resolved.unresolved;
                        method.alias_uses = resolved.alias_uses;
                    }
                }
                Item::EffectAlias(decl) => {
                    let key = (module.to_string(), decl.name.clone());
                    let scope = Scope {
                        alias_body: Some(&key),
                        ..Scope::of_module(module)
                    };
                    let resolved = self.in_braces(&decl.effects, &scope, cache);
                    decl.effects = resolved.effects;
                    decl.unresolved = resolved.unresolved;
                    decl.alias_uses = resolved.alias_uses;
                }
                Item::ModInline {
                    name,
                    contract,
                    program,
                    ..
                } => {
                    let child = submodule(module, name.key());
                    if let Some(allow) = &contract.allow_effects {
                        let resolved = self.in_braces(allow, &Scope::of_module(&child), cache);
                        // An incomplete ceiling sets none; that of the parent applies.
                        contract.allow_effects =
                            resolved.unresolved.is_empty().then_some(resolved.effects);
                        contract.unresolved = resolved.unresolved;
                    }
                    self.apply(program, &child, cache);
                }
                _ => {}
            }
        }
    }

    fn function(
        &self,
        func: &mut FnDecl,
        module: &str,
        block_params: &[Word],
        cache: &mut AliasCache,
    ) {
        let fn_params = func.type_params();
        let scope = Scope {
            fn_params: &fn_params,
            block_params,
            ..Scope::of_module(module)
        };
        let resolved = self.with_clauses(&func.effects, &mut func.effect_aliases, &scope, cache);
        func.effects = resolved.effects;
        func.unresolved = resolved.unresolved;
        func.alias_uses = resolved.alias_uses;
    }

    /// Resolves every `with` of one signature: the names in braces, and those without.
    fn with_clauses(
        &self,
        in_braces: &EffectSet,
        bare: &mut Vec<String>,
        scope: &Scope<'_>,
        cache: &mut AliasCache,
    ) -> Resolved {
        let mut resolved = self.in_braces(in_braces, scope, cache);
        for name in bare.drain(..) {
            match self.resolve_name(&name, scope, Form::Bare) {
                // A name without braces cannot have a modifier.
                Resolution::Alias(alias) => {
                    resolved.record_alias_use(&name, alias);
                    self.expand_alias(alias, &name, scope.alias_body, &mut resolved, cache);
                }
                Resolution::Effect(effect) => {
                    resolved.reject(&name, Why::NotAnAlias(effect.to_string()));
                }
                Resolution::Unresolved(why) => resolved.reject(&name, why),
            }
        }
        resolved
    }

    fn in_braces(
        &self,
        written: &EffectSet,
        scope: &Scope<'_>,
        cache: &mut AliasCache,
    ) -> Resolved {
        let mut resolved = Resolved::default();
        for spec in written.specs() {
            // Resolve the name of a built-in effect too: the program may declare it.
            let name = spec.effect.name();
            match self.resolve_name(name, scope, Form::InBraces) {
                Resolution::Effect(effect) => resolved.effects.insert_spec(EffectSpec {
                    effect,
                    ..spec.clone()
                }),
                Resolution::Alias(alias) => {
                    resolved.record_alias_use(name, alias);
                    let expansion =
                        self.expand_alias(alias, name, scope.alias_body, &mut resolved, cache);
                    // A modifier on an alias would not be enforced. A circular alias is reported
                    // only as circular.
                    if let (Expansion::Expanded, Some(marks)) = (expansion, spec.marks()) {
                        resolved.reject(name, Why::Marked(marks));
                    }
                }
                Resolution::Unresolved(why) => resolved.reject(name, why),
            }
        }
        resolved
    }

    /// Adds the effects of an alias, written as `name` in the body of the alias `alias_body`.
    fn expand_alias(
        &self,
        alias: &Alias,
        name: &str,
        alias_body: Option<&Key>,
        resolved: &mut Resolved,
        cache: &mut AliasCache,
    ) -> Expansion {
        if alias_body.is_some_and(|alias_body| self.reaches(&alias.key, alias_body)) {
            resolved.reject(name, Why::Circular);
            return Expansion::Circular;
        }
        // It is not cyclic with the alias being resolved, so the recursion terminates.
        let alias_result = match cache.get(&alias.key) {
            Some(known) => known.clone(),
            None => {
                let scope = Scope {
                    alias_body: Some(&alias.key),
                    ..Scope::of_module(&alias.key.0)
                };
                let result = self.in_braces(&alias.written, &scope, cache);
                cache.insert(alias.key.clone(), result.clone());
                result
            }
        };
        resolved.effects.extend_from(&alias_result.effects);
        if !alias_result.unresolved.is_empty() {
            resolved.reject(name, Why::ReportedElsewhere);
        }
        Expansion::Expanded
    }

    /// Whether the alias `from` refers to the alias `to`, directly or through other aliases.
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
                alias_body: Some(key),
                ..Scope::of_module(&key.0)
            };
            for effect in alias.written.iter() {
                let Effect::Custom(name) = effect else {
                    continue;
                };
                if let Resolution::Alias(next) =
                    self.resolve_name(name.written(), &scope, Form::InBraces)
                {
                    open.push(&next.key);
                }
            }
        }
        false
    }

    /// Resolves a name. This is the only place that does.
    fn resolve_name(&self, name: &str, scope: &Scope<'_>, form: Form) -> Resolution<'_> {
        if name.contains('<') {
            return Resolution::Unresolved(Why::TypeArguments);
        }
        if let Form::InBraces = form {
            let params = scope.fn_params.iter().map(Word::written);
            if let Some(param) = declared_as(name, params) {
                return Resolution::Effect(Effect::Custom(Word::from_source(param)));
            }
            let built_in = Effect::parse(name);
            if !matches!(built_in, Effect::Custom(_)) {
                let own = declared_as(name, self.declared());
                let own = own.map(|own| Effect::Custom(Word::from_source(own)));
                return Resolution::Effect(own.unwrap_or(built_in));
            }
            if scope.block_params.contains(&Word::from_source(name)) {
                return Resolution::Unresolved(Why::ParamOfBlock);
            }
        }
        if let Some(found) = self.lookup(name, scope, form) {
            return found;
        }
        if self.has_unread_modules {
            return Resolution::Unresolved(Why::ReportedElsewhere);
        }
        // Only the alias itself has the name (`type A = { A };`).
        let anywhere = Scope {
            alias_body: None,
            ..*scope
        };
        let is_itself = scope.alias_body.is_some() && self.lookup(name, &anywhere, form).is_some();
        Resolution::Unresolved(if is_itself {
            Why::Circular
        } else {
            Why::Unknown
        })
    }

    fn lookup(&self, name: &str, scope: &Scope<'_>, form: Form) -> Option<Resolution<'_>> {
        match name.rsplit_once("::") {
            Some((prefix, short)) => {
                // A module is identified by the keys of its path.
                let prefix: Vec<Word> = prefix.split("::").map(Word::from_source).collect();
                self.lookup_path(&path_key(&prefix), short, scope, form)
            }
            None => self.lookup_name(name, scope, form),
        }
    }

    fn lookup_path(
        &self,
        prefix: &str,
        short: &str,
        scope: &Scope<'_>,
        form: Form,
    ) -> Option<Resolution<'_>> {
        let modules = candidate_modules(prefix, scope.module);
        let alias = modules
            .iter()
            .find_map(|module| self.alias_at(module, short, scope.alias_body));
        if let Some(alias) = alias {
            return Some(resolve_alias(alias));
        }
        let is_effect = modules.iter().any(|module| {
            self.effects
                .contains(&(module.clone(), Word::from_source(short)))
        });
        if is_effect {
            return Some(Resolution::Unresolved(match form {
                Form::InBraces => Why::PathToEffect(short.to_string()),
                Form::Bare => Why::NotAnAlias(short.to_string()),
            }));
        }
        // `std::Clock`: the effect of rsfx, whatever the program declares.
        let of_rsfx =
            Effect::of_rsfx(Word::from_source(short).key()).filter(|_| prefix == "std")?;
        Some(match form {
            Form::InBraces => Resolution::Effect(of_rsfx),
            Form::Bare => Resolution::Unresolved(Why::NotAnAlias(format!("std::{short}"))),
        })
    }

    fn lookup_name(&self, name: &str, scope: &Scope<'_>, form: Form) -> Option<Resolution<'_>> {
        let enclosing = self_and_ancestors(scope.module)
            .find_map(|module| self.alias_at(module, name, scope.alias_body));
        if let Some(alias) = enclosing {
            return Some(resolve_alias(alias));
        }
        let word = Word::from_source(name);
        let implicit = ImplicitEffect::from_name(word.key());
        let is_declared = self.effects.iter().any(|(_, effect)| *effect == word);
        let is_effect = is_declared || implicit.is_some();
        if let Form::InBraces = form {
            if is_declared {
                return Some(Resolution::Effect(Effect::Custom(word)));
            }
            if let Some(implicit) = implicit {
                return Some(Resolution::Effect(implicit.into()));
            }
        }
        // By their keys, so by their modules.
        let others: Vec<&Alias> = self
            .aliases
            .values()
            .filter(|alias| {
                alias.key.1 == Word::from_source(name) && scope.alias_body != Some(&alias.key)
            })
            .collect();
        match others.as_slice() {
            [] => {}
            [alias] => return Some(resolve_alias(alias)),
            many => {
                let modules = many.iter().map(|alias| alias.key.0.clone()).collect();
                return Some(Resolution::Unresolved(Why::Ambiguous(modules)));
            }
        }
        if self.has_unread_modules {
            return None;
        }
        let is_built_in = !matches!(Effect::parse(name), Effect::Custom(_));
        let is_param = scope.fn_params.contains(&Word::from_source(name));
        (is_effect || is_built_in || is_param)
            .then(|| Resolution::Unresolved(Why::NotAnAlias(name.to_string())))
    }

    fn alias_at(&self, module: &str, name: &str, alias_body: Option<&Key>) -> Option<&Alias> {
        let alias = self
            .aliases
            .get(&(module.to_string(), Word::from_source(name)))?;
        (alias_body != Some(&alias.key)).then_some(alias)
    }
}

fn resolve_alias(alias: &Alias) -> Resolution<'_> {
    if alias.is_duplicate {
        let path = submodule(&alias.key.0, alias.key.1.written());
        Resolution::Unresolved(Why::Duplicate(path))
    } else {
        Resolution::Alias(alias)
    }
}

/// Iterates over a module and its ancestors, up to the root (`""`).
fn self_and_ancestors(module: &str) -> impl Iterator<Item = &str> {
    std::iter::successors(Some(module), |at| (!at.is_empty()).then(|| parent(at)))
}

/// Returns the modules that the path `prefix` may refer to from the module `from`, in lookup order.
fn candidate_modules(prefix: &str, from: &str) -> Vec<String> {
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
    let below = self_and_ancestors(from)
        .filter(|module| !module.is_empty())
        .map(|module| submodule(module, prefix));
    std::iter::once(prefix.to_string()).chain(below).collect()
}

/// Returns the type parameters of the header of an `impl`.
fn impl_params(header: &str) -> Vec<Word> {
    // rustc reports a header that cannot be parsed.
    syn::parse_str::<syn::ItemImpl>(&format!("{header} {{}}"))
        .map(|item| param_names(&item.generics))
        .unwrap_or_default()
}

/// Returns the type parameters of an `#[effect] trait`.
fn trait_params(raw_trait: &str) -> Vec<Word> {
    syn::parse_str::<syn::ItemTrait>(raw_trait)
        .map(|item| param_names(&item.generics))
        .unwrap_or_default()
}

#[cfg(test)]
mod tests {
    use crate::domain::effect_check::check_effects;
    use crate::domain::parser::parse_program;
    use crate::domain::word::Word;

    /// The diagnostics of `check_effects`, as `code line: message`.
    fn diagnostics(source: &str) -> Vec<String> {
        check_effects(&parse_program(source).unwrap())
            .iter()
            .map(|one| format!("{} {}: {}", one.code, one.line, one.message))
            .collect()
    }

    /// Asserts exactly one diagnostic, which starts with `start` and contains `part`.
    fn one(source: &str, start: &str, part: &str) {
        let reports = diagnostics(source);
        assert_eq!(reports.len(), 1, "{source}\n{reports:#?}");
        assert!(
            reports[0].starts_with(start) && reports[0].contains(part),
            "{source}\n{reports:#?}"
        );
    }

    fn accepted(source: &str) {
        assert_eq!(diagnostics(source), Vec::<String>::new(), "{source}");
    }

    const TWO: &str =
        "mod a { pub type IoSet = { Console }; }\nmod b { pub type IoSet = { Console }; }\n";

    #[test]
    fn an_alias_name_in_two_modules_is_reported_wherever_it_is_written() {
        let both =
            "which is an ambiguous alias, declared in `a`, `b`: write its path, such as `a::IoSet`";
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
            let reports = diagnostics(&format!("{TWO}{user}\n"));
            assert_eq!(reports.len(), 1, "{user}: {reports:#?}");
            assert!(
                reports[0].starts_with("E0103 ") && reports[0].ends_with(&format!("{head}{both}")),
                "{user}: {reports:#?}"
            );
        }
        let third = "mod c { pub type IoSet = { Console }; }\nfn f() with IoSet {}\n";
        one(
            &format!("{TWO}{third}"),
            "E0103 4: ",
            "which is an ambiguous alias, declared in `a`, `b`, `c`: ",
        );
    }

    #[test]
    fn an_undeclared_name_is_no_effect() {
        let unknown = "which is not a declared effect or alias: declare it with `#[effect]`, or as `type Clokc = { .. };`";
        for user in [
            "fn f() with { Clokc } {}",
            "fn f() with Clokc {}",
            "#[allow_effects(Clokc)]\nmod c {}",
        ] {
            one(user, "E0103 ", unknown);
        }
        // It requires nothing of a caller, and neither the caller nor the body is reported for it.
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
    fn an_alias_of_the_module_or_an_ancestor_takes_precedence() {
        accepted(
            "mod a {\n    type P = { Console };\n    fn own() with P { println!(\"x\"); }\n    mod b {\n        fn parents() with { P } { println!(\"x\"); }\n    }\n}\nmod z { pub type P = { Clock }; }\n",
        );
    }

    #[test]
    fn an_alias_is_resolved_by_its_path() {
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
        // The root has no parent.
        one(
            "type Root = { Console };\nmod a { fn f() with super::super::Root {} }\n",
            "E0103 2: ",
            "which is not a declared effect or alias",
        );
        // The path from the root takes precedence.
        accepted(
            "mod a { pub type P = { Console }; }\nmod b {\n    mod a { pub type P = { Clock }; }\n    pub fn f() with a::P { println!(\"x\"); }\n}\n",
        );
    }

    #[test]
    fn a_path_does_not_end_the_signature() {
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
    fn a_nested_alias_is_resolved_where_it_is_declared() {
        accepted(
            "type A = { B };\ntype B = { C };\ntype C = { D };\ntype D = { Console };\nfn f() with A { println!(\"x\"); }\n",
        );
        accepted(
            "mod a {\n    type Inner = { Console };\n    pub type Outer = { Inner };\n}\nmod b { type Inner = { Clock }; }\nfn f() with a::Outer { println!(\"x\"); }\n",
        );
    }

    #[test]
    fn a_cycle_of_aliases_is_reported_in_each_of_them() {
        let source = "type A = { B };\ntype B = { A };\ntype C = { A };\nfn f() with C { println!(\"x\"); }\n";
        let reports = diagnostics(source);
        assert_eq!(reports.len(), 2, "{reports:#?}");
        let circle = "which is a cyclic alias reference: remove it from one of the aliases";
        assert_eq!(
            reports,
            [
                format!("E0103 1: effect alias `A` names `B`, {circle}"),
                format!("E0103 2: effect alias `B` names `A`, {circle}"),
            ]
        );
        one("type A = { A };\n", "E0103 1: ", circle);
        let four =
            diagnostics("type A = { B };\ntype B = { C };\ntype C = { D };\ntype D = { A };\n");
        assert!(
            four.len() == 4 && four.iter().all(|report| report.ends_with(circle)),
            "{four:#?}"
        );
        one(
            "mod a { pub type P = { crate::a::P }; }\n",
            "E0103 1: ",
            circle,
        );
    }

    #[test]
    fn duplicate_alias_definitions_are_accepted_only_when_identical() {
        let user = "fn f() with os::P { println!(\"x\"); }\n";
        let split = |other: &str| {
            format!(
                "#[cfg(unix)]\nmod os {{ pub type P = {{ Console }}; }}\n#[cfg(not(unix))]\nmod os {{ pub type P = {{ {other} }}; }}\n{user}"
            )
        };
        accepted(&split("Console"));
        let twice = "which has conflicting definitions as `os::P`: keep one of them";
        one(&split("Clock"), "E0103 5: ", twice);
        one(
            "type A = { Console };\ntype A = { Clock };\nfn f() with A { println!(\"x\"); }\n",
            "E0103 3: ",
            "which has conflicting definitions as `A`",
        );
    }

    #[test]
    fn an_effect_resolves_even_if_another_module_has_an_alias_of_its_name() {
        let ports = "mod a { #[effect] pub trait Store { fn put(&mut self); } }\nmod b { pub type Store = { Console }; }\n";
        accepted(&format!(
            "{ports}mod c {{\n    use crate::a::Store;\n    pub fn f() with {{ mut Store }} {{ Store::put(); }}\n}}\n"
        ));
        // Without braces, the name refers to an alias only.
        accepted(&format!(
            "{ports}fn f() with Store {{ println!(\"x\"); }}\n"
        ));
        accepted(
            "#[effect]\ntrait Store { fn put(&mut self); }\ntype Store = { mut Store };\nfn f() with Store { Store::put(); }\n",
        );
    }

    #[test]
    fn effects_assigned_by_rsfx_and_type_parameters_are_effects() {
        accepted("fn f() with { Env, Process, Thread, Random, Static, Ffi } {}\n");
        // They also take precedence over an alias of another module.
        one(
            "mod a { pub type Process = { Console }; }\nfn f() with { Process } { println!(\"x\"); }\n",
            "E0101 2: ",
            "requiring effect `Console`",
        );
        one(
            "#[effect]\ntrait Tx { fn go(&self); }\nfn run<E: Tx>(e: &E) with E {}\n",
            "E0103 3: ",
            "which is an effect, not an alias: write it as `with { E }`",
        );
        accepted("#[effect]\ntrait Tx { fn go(&self); }\nfn run<E: Tx>(e: &E) with { E } {}\n");
        accepted(
            "#[effect]\ntrait Tx { fn go(&self) -> u64; }\n#[effect]\ntrait Runner {\n    fn run<E: Tx>(&self, e: &E) -> u64 with { E } { e.go() }\n    fn ask<E: Tx>(&self, e: &E) -> u64 with { E };\n}\n",
        );
        one(
            "#[effect]\ntrait Tx { fn go(&self); }\n#[effect]\ntrait Runner<E: Tx> { fn run(&self, e: &E) with { E }; }\n",
            "E0103 4: ",
            "which is a type parameter of the enclosing `impl` or trait: ",
        );
    }

    #[test]
    fn an_effect_is_not_an_alias_and_takes_no_path() {
        let store = "mod ports { #[effect] pub trait Store { fn put(&self); } }\n";
        let bare = "which is an effect, not an alias: write it as `with { Store }`";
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
            "which is an effect: write it as `Store` without its path (import it with `use`)",
        );
        one(
            "struct W<T>(T);\nimpl<T> W<T> {\n    fn f(&self) with { T } {}\n}\n",
            "E0103 3: ",
            "which is a type parameter of the enclosing `impl` or trait: only a type parameter of the function can be an effect",
        );
    }

    #[test]
    fn neither_an_effect_nor_an_alias_takes_type_arguments() {
        one(
            "#[effect]\ntrait Store<T> { fn put(&self, t: T); }\nfn f() with { Store<u64> } {}\n",
            "E0103 3: ",
            "names `Store<u64>` in its `with`, which has type arguments: effects and aliases take none",
        );
    }

    #[test]
    fn an_incomplete_with_is_reported_once() {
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
    fn an_incomplete_ceiling_leaves_that_of_the_parent() {
        let reports = diagnostics(
            "#[allow_effects()]\nmod outer {\n    #[allow_effects(Clokc)]\n    mod inner {\n        pub fn f() with { Console } { println!(\"x\"); }\n    }\n}\n",
        );
        assert_eq!(reports.len(), 2, "{reports:#?}");
        assert!(reports[0].starts_with("E0103 3: "), "{reports:#?}");
        assert!(reports[1].starts_with("E0401 5: "), "{reports:#?}");
    }

    #[test]
    fn an_unread_module_may_declare_the_name() {
        accepted("mod gone;\nfn f() with { Clokc } { println!(\"x\"); }\n");
        accepted("mod gone;\ntype Store = { mut Store };\nfn f() with Store {}\n");
        accepted(
            "mod gone;\n#[effect]\ntrait Store { fn put(&mut self); }\nfn f() with Store { Store::put(); }\n",
        );
    }

    /// A program with an `#[effect]` called `name`, and a function `f` with that effect and the body
    /// `body`.
    fn under(name: &str, body: &str) -> String {
        format!(
            "#[effect]\ntrait {name} {{ fn go(&self); }}\nfn f() with {{ {name} }} {{ {body} }}\n"
        )
    }

    const CLOCK: &str = "#[effect]\ntrait Clock { fn now(&self) -> std::time::SystemTime; }\n";

    #[test]
    fn an_effect_of_the_program_does_not_cover_the_standard_library() {
        let clock = |name: &str| {
            format!(
                "#[effect]\ntrait {name} {{ fn now(&self) -> u64; }}\nstruct Fixed;\nimpl {name} for Fixed {{ fn now(&self) -> u64 {{ 1 }} }}\nfn stamp() -> std::time::SystemTime with {{ {name} }} {{ std::time::SystemTime::now() }}\nfn main() {{ using {name} = Fixed; stamp(); }}\n"
            )
        };
        let calls = "E0101 5: function `stamp` calls function `std::time::SystemTime::now` requiring effect";
        assert_eq!(
            diagnostics(&clock("Clock")),
            [format!(
                "{calls} `std::Clock`, which is not declared in `with {{ ... }}`; `Clock` is an `#[effect]` of the program, not this effect"
            )]
        );
        assert_eq!(
            diagnostics(&clock("Timer")),
            [format!(
                "{calls} `Clock`, which is neither declared in `with {{ ... }}` nor provided by `using Clock = ...`"
            )]
        );

        let atomic = "std::sync::atomic::AtomicU64";
        let kept = format!("static N: {atomic} = {atomic}::new(0);\n");
        for (name, body, built_in) in [
            ("Fs", "let _ = std::fs::read(\"x\");", "FS"),
            ("FS", "let _ = std::fs::read(\"x\");", "FS"),
            (
                "Net",
                "let _ = std::net::TcpStream::connect(\"a:1\");",
                "Net",
            ),
            (
                "Blocking",
                "std::thread::sleep(std::time::Duration::ZERO);",
                "Blocking",
            ),
            ("Env", "let _ = std::env::var(\"x\");", "Env"),
            ("Process", "std::process::exit(0);", "Process"),
            ("Thread", "std::thread::yield_now();", "Thread"),
            (
                "Random",
                "let _ = std::collections::hash_map::RandomState::new();",
                "Random",
            ),
            (
                "Static",
                "N.fetch_add(1, std::sync::atomic::Ordering::SeqCst);",
                "Static",
            ),
        ] {
            one(
                &format!("{}{kept}", under(name, body)),
                "E0101 3: function `f` ",
                &format!(
                    "requiring effect `std::{built_in}`, which is not declared in `with {{ ... }}`; `{name}` is an `#[effect]` of the program, not this effect"
                ),
            );
        }
        one(
            &under("Console", "println!(\"x\");"),
            "E0101 3: function `f` calls macro `println` requiring effect `std::Console`",
            "`Console` is an `#[effect]` of the program",
        );
        assert_eq!(
            diagnostics(
                "#[effect]\ntrait Store { fn put(&self); }\nfn stamp<Clock: Store>() -> std::time::SystemTime with { Clock } { std::time::SystemTime::now() }\n"
            ),
            [
                "E0101 3: function `stamp` calls function `std::time::SystemTime::now` requiring effect `std::Clock`, which is not declared in `with { ... }`; `Clock` is a type parameter of the function, not this effect"
            ]
        );
        accepted(&format!(
            "{CLOCK}fn f() -> std::time::SystemTime with {{ std::Clock }} {{ std::time::SystemTime::now() }}\n"
        ));
    }

    #[test]
    fn a_declared_name_resolves_to_the_effect_of_the_program() {
        use crate::domain::ast::{Effect, Item};
        use crate::domain::std_effects::std_effect;

        for name in [
            "Console", "Fs", "FS", "Clock", "Net", "STM", "Stm", "Async", "Blocking", "Alloc",
            "Env", "Process", "Thread", "Random", "Static", "Ffi",
        ] {
            let program = parse_program(&under(name, "")).unwrap();
            let Some(Item::Function(f)) = program.items.last() else {
                panic!("{name}: {:?}", program.items);
            };
            assert_eq!(
                f.effects.iter().collect::<Vec<_>>(),
                [&Effect::Custom(Word::from_source(name))],
                "{name}"
            );
            let taken =
                Effect::of_rsfx(name).and_then(|of_rsfx| program.shadowed_effects.get(&of_rsfx));
            assert_eq!(taken.map(Word::written), Some(name), "{name}");
        }
        for path in [
            "std::fs::read",
            "std::net::TcpStream::connect",
            "std::io::stdout",
            "std::time::SystemTime::now",
            "std::env::var",
            "std::process::exit",
            "std::thread::sleep",
            "std::thread::spawn",
            "std::collections::hash_map::RandomState::new",
        ] {
            let parts: Vec<Word> = path.split("::").map(Word::from_source).collect();
            let effect = std_effect(&parts);
            assert!(
                matches!(&effect, Some(effect) if !matches!(effect, Effect::Custom(_))),
                "{path}: {effect:?}"
            );
        }
    }

    #[test]
    fn a_handler_and_a_std_effect_coexist_with_an_effect_of_the_same_name() {
        let real = format!(
            "{CLOCK}struct Real;\nfn read() -> std::time::SystemTime with {{ std::Clock }} {{ std::time::SystemTime::now() }}\nimpl Clock for Real {{ fn now(&self) -> std::time::SystemTime {{ let _ = std::time::SystemTime::now(); read() }} }}\nfn main() with {{ Console, std::Clock }} {{ using Clock = Real; println!(\"{{:?}}\", Clock::now()); }}\n"
        );
        accepted(&real);
        for (user, part) in [
            (
                "fn bare() -> std::time::SystemTime with { Clock } { std::time::SystemTime::now() }",
                "function `bare` calls function `std::time::SystemTime::now` requiring effect `std::Clock`",
            ),
            (
                "fn through() -> std::time::SystemTime with { Clock } { read() }",
                "requiring effect `std::Clock`",
            ),
        ] {
            one(&format!("{real}{user}\n"), "E0101 ", part);
        }
    }

    #[test]
    fn both_effects_of_a_name_are_written_side_by_side() {
        accepted(&format!(
            "{CLOCK}fn both() -> std::time::SystemTime with {{ Clock, std::Clock }} {{ let _ = Clock::now(); std::time::SystemTime::now() }}\n"
        ));
        accepted(&format!(
            "{CLOCK}type Real = {{ std::Clock }};\nfn a() with Real {{ let _ = std::time::SystemTime::now(); }}\nfn b() with {{ Real }} {{ a() }}\n"
        ));
        one(
            &format!(
                "{CLOCK}#[allow_effects(Clock)]\nmod low {{ pub fn read() with {{ std::Clock }} {{}} }}\n"
            ),
            "E0401 ",
            "declares effect `std::Clock`",
        );
        one(
            &format!(
                "{CLOCK}#[allow_effects(std::Clock)]\nmod low {{ pub fn tick() with {{ Clock }} {{}} }}\n"
            ),
            "E0401 ",
            "declares effect `Clock`",
        );
        accepted(&format!(
            "{CLOCK}#[allow_effects(std::Clock)]\nmod low {{ pub fn read() with {{ std::Clock }} {{}} }}\n"
        ));
    }

    #[test]
    fn a_std_path_equals_the_plain_name_if_no_effect_is_declared() {
        accepted(
            "fn a() with { Clock } { let _ = std::time::SystemTime::now(); }\nfn b() with { std::Clock } { let _ = std::time::SystemTime::now(); a(); }\nfn c() with { Clock } { b() }\n",
        );
        one("fn f() with { std::Nope } {}\n", "E0103 1: ", "std::Nope");
        one(
            "fn f() with std::Clock {}\n",
            "E0103 1: ",
            "write it as `with { std::Clock }`",
        );
        accepted(
            "mod std { pub type Clock = { Console }; }\nfn f() with { std::Clock } { println!(\"x\"); }\n",
        );
    }

    #[test]
    fn an_effect_of_the_program_does_not_cover_a_macro_expansion_needing_the_std_effect() {
        one(
            "#[effect]\ntrait Console { fn go(&self); }\nmacro_rules! shout { () => { println!(\"x\") } }\nfn f() with { Console } { shout!(); }\n",
            "E0101 4: ",
            "calls macro `println` requiring effect `std::Console`, which is not declared in `with { ... }`; `Console` is an `#[effect]` of the program, not this effect (in the expansion of `shout!`)",
        );
    }

    #[test]
    fn a_rule_against_a_built_in_effect_applies_to_its_name() {
        let effect = |name: &str| format!("#[effect]\ntrait {name} {{ fn go(&self); }}\n");
        one(
            &format!("{}fn f() with {{ Fs, STM }} {{}}\n", effect("Fs")),
            "E0102 3: ",
            "`STM`",
        );
        one(
            &format!(
                "{}async fn f() with {{ Blocking }} {{}}\n",
                effect("Blocking")
            ),
            "E0204 3: ",
            "`Blocking`",
        );
        one(
            &format!(
                "{}#[no_alloc]\nfn f() with {{ Alloc }} {{}}\n",
                effect("Alloc")
            ),
            "E0404 ",
            "declares `Alloc` effect",
        );
        one(
            &format!("{}fn f() with {{ STM, Console }} {{}}\n", effect("STM")),
            "E0102 3: ",
            "declares `STM` together with external IO effect `Console`",
        );
        one(
            &format!(
                "{}fn f() with {{ Async, Blocking }} {{}}\n",
                effect("Async")
            ),
            "E0204 3: ",
            "declares `Blocking`",
        );
        // Also for a callee.
        one(
            &format!(
                "{}fn slow() with {{ Blocking }} {{}}\nfn f() with {{ Blocking }} {{ let _task = async {{ slow(); }}; }}\n",
                effect("Blocking")
            ),
            "E0204 4: ",
            "calls `slow`, which has the effect `Blocking`, in `async` code",
        );
        let mut of_callee = diagnostics(&format!(
            "{}fn make() with {{ Alloc }} {{}}\n#[no_alloc]\nfn f() with {{}} {{ make(); }}\n",
            effect("Alloc")
        ));
        of_callee.retain(|report| report.starts_with("E0404 "));
        assert_eq!(
            of_callee,
            [
                "E0404 5: function `f` is marked `#[no_alloc]` and cannot call `make`, which allocates: `make` -> declares `Alloc` (line 3)"
            ]
        );
    }

    #[test]
    fn a_shadowed_effect_of_rsfx_is_named_with_std_in_diagnostics() {
        let effect = |name: &str| format!("#[effect]\ntrait {name} {{ fn go(&self); }}\n");
        for (name, rest, start, part) in [
            (
                "Fs",
                "fn f() with { std::Fs, STM } {}",
                "E0102 3: ",
                "declares `STM` together with external IO effect `std::FS`",
            ),
            (
                "STM",
                "fn f() with { std::STM, Console } {}",
                "E0102 3: ",
                "declares `std::STM` together with external IO effect `Console`",
            ),
            (
                "Blocking",
                "async fn f() with { std::Blocking } {}",
                "E0204 3: ",
                "declares `std::Blocking`; ",
            ),
            (
                "Blocking",
                "fn slow() with { std::Blocking } {}\nfn f() with { std::Blocking } { let _task = async { slow(); }; }",
                "E0204 4: ",
                "calls `slow`, which has the effect `std::Blocking`, in `async` code",
            ),
            (
                "Alloc",
                "#[no_alloc]\nfn f() with { std::Alloc } {}",
                "E0404 ",
                "declares `std::Alloc` effect",
            ),
        ] {
            one(&format!("{}{rest}\n", effect(name)), start, part);
        }
        let mut of_callee = diagnostics(&format!(
            "{}fn make() with {{ std::Alloc }} {{}}\n#[no_alloc]\nfn f() with {{}} {{ make(); }}\n",
            effect("Alloc")
        ));
        of_callee.retain(|report| report.starts_with("E0404 "));
        assert_eq!(
            of_callee,
            [
                "E0404 5: function `f` is marked `#[no_alloc]` and cannot call `make`, which allocates: `make` -> declares `std::Alloc` (line 3)"
            ]
        );
    }

    #[test]
    fn a_handler_declaring_the_other_effect_of_the_name_gets_both_names() {
        for (operation, handler) in [("Clock", "std::Clock"), ("std::Clock", "Clock")] {
            one(
                &format!(
                    "{CLOCK}#[effect]\ntrait Log {{ fn put(&self) with {{ {operation} }}; }}\nstruct X;\nimpl Log for X {{ fn put(&self) with {{ {handler} }} {{}} }}\n"
                ),
                "E0109 6: ",
                &format!(
                    "method `put` has `with {{ {handler} }}`, but `Log` declares it with `{{ {operation} }}`"
                ),
            );
        }
    }

    #[test]
    fn an_effect_struct_named_like_a_std_effect_covers_only_its_ports() {
        let net = "#[effect]\ntrait Wire { fn send(&self); }\n#[effect]\nstruct Net<'a> { pub wire: &'a dyn Wire }\nimpl<'a> Net<'a> { pub fn go(&self) { self.wire.send() } }\nfn run() with { Net } { Net::go() }\n";
        accepted(net);
        one(
            &format!(
                "{net}fn bad() with {{ Net }} {{ let _ = std::net::TcpStream::connect(\"a:1\"); }}\n"
            ),
            "E0101 ",
            "requiring effect `std::Net`, which is not declared in `with { ... }`; `Net` is an `#[effect]` of the program",
        );
    }

    #[test]
    fn derived_programs_keep_the_shadowed_names() {
        use crate::domain::macros::Configured;
        use crate::domain::test_code::without_tests;

        let program = parse_program(&under("Clock", "")).unwrap();
        assert!(!program.shadowed_effects.is_empty());
        assert_eq!(
            Configured::of(&program, None).expanded.shadowed_effects,
            program.shadowed_effects
        );
        assert_eq!(
            without_tests(&program).shadowed_effects,
            program.shadowed_effects
        );
    }
}
