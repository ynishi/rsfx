//! Detects a configuration that is probably invalid because a name is unresolved: a crate for unix
//! and windows that is compiled for another target.
//!
//! ```text
//! #[cfg(unix)]     mod imp { .. }
//! #[cfg(windows)]  mod imp { .. }
//! fn f() { imp::run() }                 neither: `imp::run` is unresolved
//! ```
//!
//! rustc rejects it. rsfx cannot be certain, because a name may come from a source that it does not
//! analyze, so it still checks such a configuration and reports the errors there as warnings. A
//! name counts as unresolved if another configuration defines it at the same path and no visible
//! source can provide it: no glob import of another crate, no macro invocation in its module, and
//! for a method no `Deref`, no `derive`, and no trait of another crate that has a method of that
//! name.

use std::collections::{BTreeMap, BTreeSet};

use syn::spanned::Spanned;
use syn::visit::{self, Visit};

use crate::domain::ast::{Effect, Item, Program};
use crate::domain::body::parse_body;
use crate::domain::cfg_ways::{SuspectedError, Why};
use crate::domain::flow;
use crate::domain::macros::Configured;
use crate::domain::std_effects::{is_prelude, own_method};
use crate::domain::symbols::{
    Callee, Imports, Placed, ProgramNames, Symbols, Ty, foreign_item, is_std, names_of, submodule,
};
use crate::domain::types;
use crate::domain::word::{Word, is_name, joined};

/// The names of a program in all its configurations.
pub struct AllNames {
    symbols: Symbols,
    defined: ProgramNames,
    /// The local names of each function, by its module, line, and name.
    locals: BTreeMap<(String, usize, Word), BTreeSet<Word>>,
}

impl AllNames {
    /// `whole` is the program without a configuration.
    pub fn of(whole: &Configured<'_>) -> Self {
        let symbols = Symbols::of(whole);
        let mut locals: BTreeMap<_, BTreeSet<Word>> = BTreeMap::new();
        for placed in symbols.code_of(&whole.expanded).0 {
            let names = locals.entry(key_of(&placed)).or_default();
            if let Ok(body) = parse_body(&placed.func.body, 1) {
                let mut inner = UsedNames::default();
                inner.visit_block(&body.block);
                names.append(&mut inner.locals);
            }
            names.extend(types::uses_in(&placed.func).names.into_keys());
        }
        Self {
            defined: symbols.program_names(),
            symbols,
            locals,
        }
    }
}

fn key_of(placed: &Placed<'_>) -> (String, usize, Word) {
    let func = &placed.func;
    (placed.module.clone(), func.span.line, func.name.clone())
}

/// The first unresolved name of a configuration. `crates`: the names of the dependencies, if they
/// are known.
pub fn unresolved_name(
    configured: &Configured<'_>,
    all_names: &AllNames,
    crates: Option<&BTreeSet<String>>,
) -> Option<SuspectedError> {
    let symbols = &Symbols::of(configured);
    // The names in the expansion of a macro of the program are known. A call that is left there
    // may expand to any.
    let config = &*configured.expanded;
    let mut macros = MacroSources::default();
    macros.read(config, "");
    let resolver = Resolver {
        symbols,
        defined: symbols.program_names(),
        all_names,
        crates,
        macros,
    };
    resolver
        .check_signatures(config, "", None)
        .or_else(|| resolver.check_bodies(config))
}

struct Resolver<'a> {
    symbols: &'a Symbols,
    defined: ProgramNames,
    all_names: &'a AllNames,
    crates: Option<&'a BTreeSet<String>>,
    macros: MacroSources,
}

impl Resolver<'_> {
    /// Whether this path is unresolved.
    fn is_unresolved(
        &self,
        path: &[Word],
        module: &str,
        uses: &Imports,
        names: &UsedNames,
    ) -> bool {
        let Some(first) = path.first() else {
            return false;
        };
        if names.locals.contains(first) || is_prelude(first.key()) {
            return false;
        }
        let here = (module.to_string(), first.clone());
        let is_known_here =
            uses.names.contains_key(first) || self.defined.of_modules.contains(&here);
        if names.declared_elsewhere.contains(first) && !is_known_here {
            return true;
        }
        let mut unresolved = false;
        for one in self.symbols.expand_with(path, module, uses) {
            let [name, rest @ ..] = one.path.as_slice() else {
                return false;
            };
            let key = (one.module.clone(), name.clone());
            if self.defined.of_modules.contains(&key) {
                match rest.first() {
                    Some(inner) if self.type_lacks(name, inner) => unresolved = true,
                    _ => return false,
                }
            } else if is_std(name.key()) || (!rest.is_empty() && self.is_crate(name.key())) {
                return false;
            } else if self.all_names.defined.of_modules.contains(&key) {
                if self.macros.may_generate(&one.module, name.stem()) {
                    return false;
                }
                unresolved = true;
            } else if one.path.len() > path.len() {
                // The name comes from another crate.
                return false;
            }
        }
        unresolved || self.is_glob_imported_elsewhere(path, module, uses)
    }

    /// Whether a glob import that is active in another configuration imports it from another
    /// module.
    fn is_glob_imported_elsewhere(&self, path: &[Word], module: &str, uses: &Imports) -> bool {
        let found = self.all_names.symbols.expand_with(path, module, uses);
        let mut keys = found
            .into_iter()
            .filter_map(|one| Some((one.module, one.path.into_iter().next()?)));
        !self.macros.may_generate(module, path[0].stem())
            && keys.any(|key| self.all_names.defined.of_modules.contains(&key))
    }

    fn is_crate(&self, name: &str) -> bool {
        self.crates.is_some_and(|crates| crates.contains(name))
    }

    /// Whether a type lacks an associated function or variant that it has in another configuration.
    fn type_lacks(&self, ty: &Word, name: &Word) -> bool {
        let key = (ty.clone(), name.clone());
        self.all_names.defined.of_types.contains(&key)
            && !self.defined.of_types.contains(&key)
            && !self.trait_may_provide(ty, name)
    }

    /// Whether a trait may provide an item that the type does not declare itself.
    fn trait_may_provide(&self, ty: &Word, name: &Word) -> bool {
        // Every type has these.
        let is_common = matches!(
            name.key(),
            "into" | "try_into" | "from" | "try_from" | "borrow" | "borrow_mut" | "type_id"
        );
        let given = self.macros.traits.get(ty).into_iter().flatten();
        let by_trait = |of: &Word| {
            let key = (of.clone(), name.clone());
            self.defined.of_types.contains(&key) || may_provide_method(of.key(), name.key())
        };
        is_common || !self.macros.modules.is_empty() || given.into_iter().any(by_trait)
    }

    fn is_unresolved_effect(&self, effect: &Effect) -> bool {
        // A built-in effect exists in every configuration, even if another configuration declares a
        // trait with its name.
        let Effect::Custom(name) = effect else {
            return false;
        };
        self.all_names.defined.effects.contains(name) && !self.defined.effects.contains(name)
    }

    fn first_unresolved(
        &self,
        names: &UsedNames,
        module: &str,
        uses: &Imports,
        file: Option<&str>,
        first: usize,
    ) -> Option<SuspectedError> {
        let mut paths = names.paths.iter();
        let (path, line) = paths.find(|(path, _)| self.is_unresolved(path, module, uses, names))?;
        Some(unresolved_doubt(joined(path), file, first + line - 1))
    }

    /// Checks the paths outside function bodies.
    fn check_signatures(
        &self,
        program: &Program,
        module: &str,
        within: Option<&str>,
    ) -> Option<SuspectedError> {
        let file = program.file.as_deref().or(within);
        let none = Imports::default();
        let of = |text: &str, line: usize| {
            // Parse errors are reported elsewhere.
            let items = syn::parse_file(text).map(|file| file.items);
            items.unwrap_or_default().iter().find_map(|item| {
                let mut names = UsedNames {
                    skips_bodies: true,
                    ..UsedNames::default()
                };
                names.visit_item(item);
                self.first_unresolved(&names, module, &none, file, line)
            })
        };
        program.items.iter().find_map(|item| match item {
            Item::LinearStruct(decl, _) | Item::EffectStruct(decl) => {
                of(&decl.raw_struct, decl.span.line)
            }
            Item::EffectTrait(decl) => of(&decl.raw_trait, decl.span.line),
            Item::RawRust { text, span, .. } => of(text, span.line),
            Item::ImplBlock(block) => of(&format!("{} {{}}", block.header), block.span.line),
            Item::ModInline { name, program, .. } => {
                self.check_signatures(program, &submodule(module, name.key()), file)
            }
            _ => None,
        })
    }

    fn check_bodies(&self, program: &Program) -> Option<SuspectedError> {
        let (code, _) = self.symbols.code_of(program);
        // A contract names only the parameters of its function, and `result`.
        let mut code = code.iter().filter(|placed| !placed.is_contract);
        code.find_map(|placed| self.check_function(placed))
    }

    fn check_function(&self, placed: &Placed<'_>) -> Option<SuspectedError> {
        let func = &*placed.func;
        let file = self.symbols.file_of(&placed.module);
        let mut effects = func.effects.specs().map(|spec| &spec.effect);
        if let Some(effect) = effects.find(|effect| self.is_unresolved_effect(effect)) {
            return Some(unresolved_doubt(effect.to_string(), file, func.span.line));
        }
        let mut names = UsedNames::default();
        let returns = func.return_type.as_deref().unwrap_or("()");
        let head = format!("fn f{}{} -> {returns} {{}}", func.generics, func.params);
        if let Ok(head) = syn::parse_str::<syn::ItemFn>(&head) {
            names.visit_signature(&head.sig);
        }
        names.locals.extend(placed.bounds.keys().cloned());
        let uses = types::uses_in(func);
        let first = func.head_span.line;
        // Names declared in the body are not in scope in the signature; treating them as declared
        // there is harmless.
        let body = parse_body(&func.body, 1).ok()?;
        let mut inner = UsedNames::default();
        inner.visit_block(&body.block);
        names.locals.extend(inner.locals.iter().cloned());
        inner.locals.extend(names.locals.iter().cloned());
        let declared_elsewhere = self.all_names.locals.get(&key_of(placed));
        inner.declared_elsewhere = declared_elsewhere.cloned().unwrap_or_default();
        if let Some(found) = self.first_unresolved(&names, &placed.module, &uses, file, first) {
            return Some(found);
        }
        let first = func.body_span.line;
        if let Some(found) = self.first_unresolved(&inner, &placed.module, &uses, file, first) {
            return Some(found);
        }
        let line = |at: usize| first + func.body[..at].matches('\n').count();
        for using in body.usings.values() {
            // Resolve the effect against the symbols of all configurations.
            let effect = self.all_names.symbols.used_as(&using.name);
            if self.is_unresolved_effect(&effect) {
                let line = line(using.header.start);
                return Some(unresolved_doubt(effect.to_string(), file, line));
            }
        }
        let reading = flow::read(placed, self.symbols);
        let mut calls = reading.receivers.iter();
        calls.find_map(|(at, ty)| {
            let is_word = |ch: &char| ch.is_alphanumeric() || *ch == '_';
            let text = func.body.get(*at..)?;
            let (raw, text) = match text.strip_prefix("r#") {
                Some(text) => ("r#", text),
                None => ("", text),
            };
            let name: String = text.chars().take_while(is_word).collect();
            let name = Word::from_source(&format!("{raw}{name}"));
            let ty = ty.pointee();
            let unresolved = self.is_unresolved_method(ty, &name);
            unresolved.then(|| {
                let shown = format!("{}::{}", ty.name.written(), name.written());
                unresolved_doubt(shown, file, line(*at))
            })
        })
    }

    fn is_unresolved_method(&self, ty: &Ty, name: &Word) -> bool {
        // Another configuration may declare a type with the name of one of the standard library.
        let is_of_std = || ty.is_of_std() && own_method(ty, name.key()).is_some();
        ty.is_known()
            && matches!(self.symbols.method(Some(ty), name), Callee::Unknown)
            && self.type_lacks(&ty.name, name)
            && !is_of_std()
    }
}

fn unresolved_doubt(name: String, file: Option<&str>, line: usize) -> SuspectedError {
    SuspectedError {
        name,
        why: Why::Unresolved,
        file: file.map(str::to_string),
        line,
    }
}

/// Whether a trait of another crate, or its `derive`, may provide a method of this name.
fn may_provide_method(of_trait: &str, name: &str) -> bool {
    match of_trait {
        "Copy" | "Send" | "Sync" | "Unpin" | "Eq" | "Drop" => false,
        "Clone" => matches!(name, "clone" | "clone_from" | "to_owned" | "clone_into"),
        "Debug" => name == "fmt",
        "Display" => matches!(name, "fmt" | "to_string"),
        "Default" => name == "default",
        "Hash" => matches!(name, "hash" | "hash_slice"),
        "PartialEq" => matches!(name, "eq" | "ne"),
        "PartialOrd" => matches!(name, "partial_cmp" | "lt" | "le" | "gt" | "ge"),
        "Ord" => matches!(name, "cmp" | "max" | "min" | "clamp"),
        "From" | "Into" | "TryFrom" | "TryInto" => false,
        _ => true,
    }
}

// ---- sources of names that are not analyzed ----

#[derive(Default)]
struct MacroSources {
    /// The modules with a macro invocation that may expand to any item.
    modules: BTreeSet<String>,
    /// The traits implemented or derived for each type, by the last segment of their paths.
    traits: BTreeMap<Word, BTreeSet<Word>>,
    /// The items with a `derive` or attribute macro of another crate, by module. The macro may
    /// generate an item named after them: `ConfigBuilder`.
    items_with_macros: BTreeSet<(String, Word)>,
}

impl MacroSources {
    /// Whether a macro may generate an item of this name in a module.
    fn may_generate(&self, module: &str, name: &str) -> bool {
        let is_after = |(of, item): &(String, Word)| of == module && name.contains(item.stem());
        self.modules.contains(module) || self.items_with_macros.iter().any(is_after)
    }

    fn read(&mut self, program: &Program, module: &str) {
        for item in &program.items {
            let texts = match item {
                Item::RawRust { text, .. } => text.clone(),
                Item::LinearStruct(decl, _) | Item::EffectStruct(decl) => decl.raw_struct.clone(),
                Item::ImplBlock(block) => format!("{} {{}}", block.header),
                Item::ModInline { name, program, .. } => {
                    self.read(program, &submodule(module, name.key()));
                    continue;
                }
                _ => continue,
            };
            let mut inner = MacroCollector {
                module,
                macros: self,
            };
            if let Ok(file) = syn::parse_file(&texts) {
                inner.visit_file(&file);
            }
        }
    }
}

/// Whether an attribute is built into rustc or rsfx and generates no items.
fn is_builtin_attr(attr: &syn::Attribute) -> bool {
    is_builtin_attr_path(attr.path())
}

/// [`is_builtin_attr`] of an attribute with this path.
pub(crate) fn is_builtin_attr_path(path: &syn::Path) -> bool {
    const KNOWN: [&str; 25] = [
        "allow",
        "cfg",
        "cfg_attr",
        "cold",
        "default",
        "deny",
        "deprecated",
        "derive",
        "doc",
        "effect",
        "expect",
        "forbid",
        "inline",
        "linear",
        "mock",
        "must_use",
        "non_exhaustive",
        "property",
        "repr",
        "rustfmt",
        "target_feature",
        "test",
        "track_caller",
        "transition",
        "warn",
    ];
    let first = path.segments.first();
    first.is_some_and(|first| KNOWN.contains(&Word::of(&first.ident).key()))
}

struct MacroCollector<'a> {
    module: &'a str,
    macros: &'a mut MacroSources,
}

impl MacroCollector<'_> {
    fn derives(&mut self, name: &syn::Ident, attrs: &[syn::Attribute]) {
        for attr in attrs.iter().filter(|attr| is_name(attr.path(), "derive")) {
            let read = attr.parse_args_with(
                syn::punctuated::Punctuated::<syn::Path, syn::Token![,]>::parse_terminated,
            );
            let traits = read.into_iter().flatten();
            let traits = traits.filter_map(|path| names_of(&path).pop());
            let traits: Vec<Word> = traits.collect();
            // A derive macro of another crate may generate anything.
            if traits.iter().any(|of| may_provide_method(of.key(), "")) {
                self.add_item_with_macro(name);
            }
            let known = self.macros.traits.entry(Word::of(name)).or_default();
            known.extend(traits);
        }
        if attrs.iter().any(|attr| !is_builtin_attr(attr)) {
            self.add_item_with_macro(name);
        }
    }

    fn add_item_with_macro(&mut self, name: &syn::Ident) {
        let item = (self.module.to_string(), Word::of(name));
        self.macros.items_with_macros.insert(item);
    }
}

impl<'ast> Visit<'ast> for MacroCollector<'_> {
    fn visit_item_macro(&mut self, item: &'ast syn::ItemMacro) {
        let is_known = ["compile_error", "thread_local"].map(|name| {
            let path = item.mac.path.get_ident().map(Word::of);
            path.is_some_and(|path| path == name)
        });
        if item.ident.is_none() && !is_known.contains(&true) {
            self.macros.modules.insert(self.module.to_string());
        }
    }

    fn visit_item_struct(&mut self, item: &'ast syn::ItemStruct) {
        self.derives(&item.ident, &item.attrs);
    }

    fn visit_item_enum(&mut self, item: &'ast syn::ItemEnum) {
        self.derives(&item.ident, &item.attrs);
    }

    fn visit_item_impl(&mut self, item: &'ast syn::ItemImpl) {
        let ty = Ty::of(&item.self_ty);
        if let Some((_, of, _)) = &item.trait_
            && let Some(of) = names_of(of).pop()
        {
            self.macros.traits.entry(ty.name).or_default().insert(of);
        }
    }
}

// ---- names that a piece of code uses ----

#[derive(Default)]
struct UsedNames {
    /// The paths that are used, each with its first line.
    paths: BTreeMap<Vec<Word>, usize>,
    /// The names that the code declares: variables, type parameters, items.
    locals: BTreeSet<Word>,
    /// The names that the function declares in other configurations.
    declared_elsewhere: BTreeSet<Word>,
    skips_bodies: bool,
}

impl UsedNames {
    fn declare(&mut self, name: &syn::Ident) {
        self.locals.insert(Word::of(name));
    }
}

impl<'ast> Visit<'ast> for UsedNames {
    fn visit_path(&mut self, path: &'ast syn::Path) {
        let line = path.span().start().line;
        self.paths.entry(names_of(path)).or_insert(line);
        visit::visit_path(self, path);
    }

    fn visit_foreign_item(&mut self, item: &'ast syn::ForeignItem) {
        visit::visit_foreign_item(self, &foreign_item(item));
    }

    fn visit_item_use(&mut self, item: &'ast syn::ItemUse) {
        let mut uses = Imports::default();
        uses.add(&item.tree, &mut Vec::new());
        let line = item.span().start().line;
        let globs = uses.globs.into_iter().filter(|path| !path.is_empty());
        for path in uses.names.into_values().chain(globs) {
            self.paths.entry(path).or_insert(line);
        }
    }

    fn visit_pat_ident(&mut self, pat: &'ast syn::PatIdent) {
        self.declare(&pat.ident);
        visit::visit_pat_ident(self, pat);
    }

    fn visit_type_param(&mut self, param: &'ast syn::TypeParam) {
        self.declare(&param.ident);
        visit::visit_type_param(self, param);
    }

    fn visit_const_param(&mut self, param: &'ast syn::ConstParam) {
        self.declare(&param.ident);
        visit::visit_const_param(self, param);
    }

    fn visit_block(&mut self, block: &'ast syn::Block) {
        if self.skips_bodies {
            return;
        }
        for stmt in &block.stmts {
            let syn::Stmt::Item(item) = stmt else {
                continue;
            };
            match item {
                syn::Item::Const(item) => self.declare(&item.ident),
                syn::Item::Static(item) => self.declare(&item.ident),
                syn::Item::Fn(item) => self.declare(&item.sig.ident),
                syn::Item::Struct(item) => self.declare(&item.ident),
                syn::Item::Enum(item) => self.declare(&item.ident),
                syn::Item::Trait(item) => self.declare(&item.ident),
                syn::Item::Type(item) => self.declare(&item.ident),
                syn::Item::Mod(item) => self.declare(&item.ident),
                _ => {}
            }
        }
        visit::visit_block(self, block);
    }

    // Paths in these do not refer to names in the surrounding code.
    fn visit_attribute(&mut self, _: &'ast syn::Attribute) {}
    fn visit_vis_restricted(&mut self, _: &'ast syn::VisRestricted) {}

    fn visit_macro(&mut self, _: &'ast syn::Macro) {}
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::cfg::{Atom, CfgSet, KnownCfg};
    use crate::domain::cfg_strip::strip;
    use crate::domain::parser::parse_program;

    /// The unresolved name, with no option set, in a program that defines it under `a`.
    fn unresolved_without_a(text: &str) -> Option<String> {
        let program = parse_program(text).unwrap();
        let all_names = AllNames::of(&Configured::of(&program, None));
        let crates = BTreeSet::from(["known".to_string()]);
        let of = |on: CfgSet| {
            let cfg = KnownCfg::complete(on);
            let stripped = strip(&program, &cfg).0;
            let configured = Configured::of(&stripped, Some(&cfg));
            unresolved_name(&configured, &all_names, Some(&crates))
        };
        let with_a: CfgSet = [Atom::new("a", None)].into_iter().collect();
        assert_eq!(of(with_a), None, "{text}");
        of(CfgSet::default()).map(|doubt| {
            assert_eq!(doubt.why, Why::Unresolved);
            doubt.name
        })
    }

    #[test]
    fn a_name_defined_only_in_another_configuration_is_unresolved() {
        let mod_m = "#[cfg(a)] mod m { pub fn go() {} pub struct T; }\n";
        let type_t = "struct T;\n#[cfg(a)] impl T { fn go(&self) {} fn new() -> T { T } }\n";
        for (text, name) in [
            (format!("{mod_m}fn f() {{ m::go() }}"), "m::go"),
            (format!("{mod_m}fn f(t: &m::T) {{}}"), "m::T"),
            (format!("{mod_m}struct S {{ t: m::T }}"), "m::T"),
            (format!("{mod_m}use m::go;"), "m::go"),
            (format!("{mod_m}impl Clone for m::T {{}}"), "m::T"),
            ("#[cfg(a)] fn go() {}\nfn f() { go() }".to_string(), "go"),
            (
                "mod m { pub fn go() {} }\n#[cfg(a)] use m::*;\nfn f() { go() }".to_string(),
                "go",
            ),
            (format!("{type_t}fn f(t: &T) {{ t.go() }}"), "T::go"),
            (format!("{type_t}fn f() {{ T::new(); }}"), "T::new"),
            (
                "#[cfg(a)] mod m { #[effect] pub trait P { fn go(&self); } }\nfn f() with { P } {}"
                    .to_string(),
                "P",
            ),
            // `FS` and `Fs` are one name, also where the effect is not declared.
            (
                "#[cfg(a)] mod m { #[effect] pub trait Fs { fn go(&self); } }\nstruct M;\nfn f() { using FS = M; }"
                    .to_string(),
                "Fs",
            ),
            (
                "fn f() { #[cfg(a)] let n = 1; g(n) }\nfn g(n: u8) {}".to_string(),
                "n",
            ),
            // A `safe fn` defines a name, and its signature names types, like one without `safe`.
            (
                "#[cfg(a)] unsafe extern \"C\" { safe fn far(); }\nfn f() { far() }".to_string(),
                "far",
            ),
            (
                "#[cfg(a)] struct T;\nunsafe extern \"C\" { fn go(t: T); }".to_string(),
                "T",
            ),
            (
                "#[cfg(a)] struct T;\nunsafe extern \"C\" { safe fn go(t: T); }".to_string(),
                "T",
            ),
            // The macro of the program defines the name only under `a`.
            (
                "macro_rules! make { () => { #[cfg(a)] fn go() {} }; }\nmake!();\nfn f() { go() }"
                    .to_string(),
                "go",
            ),
        ] {
            assert_eq!(unresolved_without_a(&text).as_deref(), Some(name), "{text}");
        }
    }

    #[test]
    fn a_name_that_another_source_may_provide_is_not_unresolved() {
        let of_t = "struct T;\n#[cfg(a)] impl T { fn go(&self) {} fn to_string(&self) {} }\n";
        for text in [
            // The name does not depend on `a`, or its use has the same predicate.
            "mod m { pub fn go() {} }\nfn f() { m::go() }".to_string(),
            "#[cfg(a)] fn go() {}\n#[cfg(a)] fn f() { go() }".to_string(),
            "#[cfg(a)] fn go() {}\n#[cfg(not(a))] fn go() {}\nfn f() { go() }".to_string(),
            "#[cfg(a)] fn go() {}\nfn f() { #[cfg(a)] go(); }".to_string(),
            // rustc reports a name that no configuration defines.
            "#[cfg(a)] fn other() {}\nfn f() { go() }".to_string(),
            // A local name.
            "#[cfg(a)] fn go() {}\nfn f(go: fn()) { go() }".to_string(),
            "#[cfg(a)] struct T;\nfn f<T>(t: T) {}".to_string(),
            // Another crate, or a macro, may provide it.
            "#[cfg(a)] fn go() {}\nuse known::*;\nfn f() { go() }".to_string(),
            "#[cfg(a)] mod known { pub fn go() {} }\nfn f() { known::go() }".to_string(),
            "#[cfg(a)] fn go() {}\nmake!(go);\nfn f() { go() }".to_string(),
            "#[cfg(a)] struct TBuilder;\n#[derive(known::Builder)] struct T;\nfn f(b: TBuilder) {}"
                .to_string(),
            "#[cfg(a)] struct TBuilder;\n#[known::builder] struct T;\nfn f(b: TBuilder) {}"
                .to_string(),
            // A trait may also provide a method.
            format!("{of_t}#[cfg(not(a))] impl other::Goes for T {{}}\nfn f(t: &T) {{ t.go() }}"),
            format!(
                "{of_t}#[cfg(not(a))] impl std::ops::Deref for T {{}}\nfn f(t: &T) {{ t.go() }}"
            ),
            format!(
                "{of_t}#[cfg(not(a))] impl std::fmt::Display for T {{}}\nfn f(t: &T) {{ t.to_string() }}"
            ),
            // The type of the standard library has the method of its own.
            "#[cfg(a)] struct Result;\n#[cfg(a)] impl Result { fn unwrap_or(self, n: u8) {} }\nfn f(r: Result<u8, u8>) { r.unwrap_or(0); }"
                .to_string(),
        ] {
            assert_eq!(unresolved_without_a(&text), None, "{text}");
        }
        // No macro generates a name that is not derived from the name of its item.
        let text = "#[cfg(a)] mod imp { pub fn go() {} }\n#[derive(known::Serialize)] #[must_use] struct T;\nfn f() { imp::go() }";
        assert_eq!(unresolved_without_a(text).as_deref(), Some("imp::go"));
        // A trait that is known to provide other methods does not provide this one.
        let text = format!("{of_t}impl Clone for T {{}}\nfn f(t: &T) {{ t.go() }}");
        assert_eq!(unresolved_without_a(&text).as_deref(), Some("T::go"));
    }
}
