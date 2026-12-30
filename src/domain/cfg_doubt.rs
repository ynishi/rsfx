//! Whether a way the `#[cfg(..)]`s of a program can go is likely to be no program, for want of a
//! name: a crate for unix and windows that is compiled for something else.
//!
//! ```text
//! #[cfg(unix)]     mod imp { .. }
//! #[cfg(windows)]  mod imp { .. }
//! fn f() { imp::run() }                 neither: `imp::run` is not there
//! ```
//!
//! rustc refuses it. rsfx cannot be as sure, for a name may come from where it does not look, so
//! it goes on to look at such a way, and says less loudly what it finds there. A name counts as
//! missing where another way has it in the same place, and nothing in sight may give it: no
//! `use ..::*` of another crate, no call of a macro in its module, and for a method no `Deref`, no
//! `derive` and no trait of another crate that has one of its name.

use std::collections::{BTreeMap, BTreeSet};

use syn::spanned::Spanned;
use syn::visit::{self, Visit};

use crate::domain::ast::{Effect, Item, Program};
use crate::domain::body::parse_body;
use crate::domain::cfg_ways::{Doubt, Why};
use crate::domain::flow;
use crate::domain::std_effects::is_prelude;
use crate::domain::symbols::{
    Callee, Imports, NamesThere, Placed, Symbols, Ty, foreign_item, is_std, names_of, submodule,
};
use crate::domain::types;

/// The names of a program in all its ways.
pub struct Anywhere {
    symbols: Symbols,
    names: NamesThere,
    /// What each function declares itself, by its module, its line and its name.
    own: BTreeMap<(String, usize, String), BTreeSet<String>>,
}

impl Anywhere {
    pub fn of(program: &Program) -> Self {
        let symbols = Symbols::of(program);
        let mut own: BTreeMap<_, BTreeSet<String>> = BTreeMap::new();
        for placed in symbols.code_of(program).0 {
            let names = own.entry(key_of(&placed)).or_default();
            if let Ok(body) = parse_body(&placed.func.body, 1) {
                let mut inner = Names::default();
                inner.visit_block(&body.block);
                names.append(&mut inner.own);
            }
            names.extend(types::uses_in(&placed.func).names.into_keys());
        }
        Self {
            names: symbols.names_there(),
            symbols,
            own,
        }
    }
}

fn key_of(placed: &Placed<'_>) -> (String, usize, String) {
    let func = &placed.func;
    (placed.module.clone(), func.span.line, func.name.clone())
}

/// The first name that a way of a program lacks. `crates`: the names of its dependencies, if they
/// are known.
pub fn missing(
    way: &Program,
    anywhere: &Anywhere,
    crates: Option<&BTreeSet<String>>,
) -> Option<Doubt> {
    let symbols = &Symbols::of(way);
    let mut made = Made::default();
    made.read(way, "");
    let finder = Finder {
        symbols,
        there: symbols.names_there(),
        anywhere,
        crates,
        made,
    };
    finder
        .in_heads(way, "", None)
        .or_else(|| finder.in_code(way))
}

struct Finder<'a> {
    symbols: &'a Symbols,
    there: NamesThere,
    anywhere: &'a Anywhere,
    crates: Option<&'a BTreeSet<String>>,
    made: Made,
}

impl Finder<'_> {
    /// Whether what this path leads to is missing.
    fn lacks(&self, path: &[String], module: &str, uses: &Imports, names: &Names) -> bool {
        let Some(first) = path.first() else {
            return false;
        };
        if names.own.contains(first) || is_prelude(first) {
            return false;
        }
        let here = (module.to_string(), first.clone());
        let is_there = uses.names.contains_key(first) || self.there.of_modules.contains(&here);
        if names.elsewhere.contains(first) && !is_there {
            return true;
        }
        let mut is_missing = false;
        for one in self.symbols.expand_with(path, module, uses) {
            let [name, rest @ ..] = one.path.as_slice() else {
                return false;
            };
            let key = (one.module.clone(), name.clone());
            if self.there.of_modules.contains(&key) {
                match rest.first() {
                    Some(inner) if self.lacks_in_type(name, inner) => is_missing = true,
                    _ => return false,
                }
            } else if is_std(name) || (!rest.is_empty() && self.is_crate(name)) {
                return false;
            } else if self.anywhere.names.of_modules.contains(&key) {
                if self.made.may_make(&one.module, name) {
                    return false;
                }
                is_missing = true;
            } else if one.path.len() > path.len() {
                // It comes from another crate.
                return false;
            }
        }
        is_missing || self.is_brought_elsewhere(path, module, uses)
    }

    /// Whether a `use ..::*` that is there in another way brings it from another module.
    fn is_brought_elsewhere(&self, path: &[String], module: &str, uses: &Imports) -> bool {
        let found = self.anywhere.symbols.expand_with(path, module, uses);
        let mut keys = found
            .into_iter()
            .filter_map(|one| Some((one.module, one.path.into_iter().next()?)));
        !self.made.may_make(module, &path[0])
            && keys.any(|key| self.anywhere.names.of_modules.contains(&key))
    }

    fn is_crate(&self, name: &str) -> bool {
        self.crates.is_some_and(|crates| crates.contains(name))
    }

    /// Whether a type is there without a function, or a variant, that it has in another way.
    fn lacks_in_type(&self, of: &str, name: &str) -> bool {
        let key = (of.to_string(), name.to_string());
        self.anywhere.names.of_types.contains(&key)
            && !self.there.of_types.contains(&key)
            && !self.may_have(of, name)
    }

    /// Whether a trait may give a type what is not written for it.
    fn may_have(&self, of: &str, name: &str) -> bool {
        // Every type has these.
        let is_common = matches!(
            name,
            "into" | "try_into" | "from" | "try_from" | "borrow" | "borrow_mut" | "type_id"
        );
        let given = self.made.traits.get(of).into_iter().flatten();
        let by_trait = |of: &String| {
            let own = (of.clone(), name.to_string());
            self.there.of_types.contains(&own) || gives(of, name)
        };
        is_common || !self.made.modules.is_empty() || given.into_iter().any(by_trait)
    }

    fn lacks_effect(&self, effect: &Effect) -> bool {
        // One of rsfx is there in every way, whatever trait of its name another way has.
        let Effect::Custom(name) = effect else {
            return false;
        };
        self.anywhere.names.effects.contains(name) && !self.there.effects.contains(name)
    }

    fn first_of(
        &self,
        names: &Names,
        module: &str,
        uses: &Imports,
        file: Option<&str>,
        first: usize,
    ) -> Option<Doubt> {
        let mut paths = names.paths.iter();
        let (path, line) = paths.find(|(path, _)| self.lacks(path, module, uses, names))?;
        Some(doubt(path.join("::"), file, first + line - 1))
    }

    /// What is written outside of the bodies of functions.
    fn in_heads(&self, program: &Program, module: &str, within: Option<&str>) -> Option<Doubt> {
        let file = program.file.as_deref().or(within);
        let none = Imports::default();
        let of = |text: &str, line: usize| {
            // One that cannot be read is said elsewhere.
            let items = syn::parse_file(text).map(|file| file.items);
            items.unwrap_or_default().iter().find_map(|item| {
                let mut names = Names {
                    skips_bodies: true,
                    ..Names::default()
                };
                names.visit_item(item);
                self.first_of(&names, module, &none, file, line)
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
                self.in_heads(program, &submodule(module, name), file)
            }
            _ => None,
        })
    }

    fn in_code(&self, program: &Program) -> Option<Doubt> {
        let (code, _) = self.symbols.code_of(program);
        // A contract speaks of what its function is given, and `result`.
        let mut code = code.iter().filter(|placed| !placed.is_contract);
        code.find_map(|placed| self.in_function(placed))
    }

    fn in_function(&self, placed: &Placed<'_>) -> Option<Doubt> {
        let func = &*placed.func;
        let file = self.symbols.file_of(&placed.module);
        let mut effects = func.effects.specs().map(|spec| &spec.effect);
        if let Some(effect) = effects.find(|effect| self.lacks_effect(effect)) {
            return Some(doubt(effect.to_string(), file, func.span.line));
        }
        let mut names = Names::default();
        let returns = func.return_type.as_deref().unwrap_or("()");
        let head = format!("fn f{}{} -> {returns} {{}}", func.generics, func.params);
        if let Ok(head) = syn::parse_str::<syn::ItemFn>(&head) {
            names.visit_signature(&head.sig);
        }
        names.own.extend(placed.bounds.keys().cloned());
        let uses = types::uses_in(func);
        let first = func.head_span.line;
        // What the body declares stands for nothing in the head, and no harm comes of it.
        let body = parse_body(&func.body, 1).ok()?;
        let mut inner = Names::default();
        inner.visit_block(&body.block);
        names.own.extend(inner.own.iter().cloned());
        inner.own.extend(names.own.iter().cloned());
        let elsewhere = self.anywhere.own.get(&key_of(placed));
        inner.elsewhere = elsewhere.cloned().unwrap_or_default();
        if let Some(said) = self.first_of(&names, &placed.module, &uses, file, first) {
            return Some(said);
        }
        let first = func.body_span.line;
        if let Some(said) = self.first_of(&inner, &placed.module, &uses, file, first) {
            return Some(said);
        }
        let line = |at: usize| first + func.body[..at].matches('\n').count();
        for using in body.usings.values() {
            // Which effect it is where every way is looked at.
            let effect = self.anywhere.symbols.used_as(&using.name);
            if self.lacks_effect(&effect) {
                let line = line(using.header.start);
                return Some(doubt(effect.to_string(), file, line));
            }
        }
        let reading = flow::read(placed, self.symbols);
        let mut calls = reading.receivers.iter();
        calls.find_map(|(at, ty)| {
            let is_word = |ch: &char| ch.is_alphanumeric() || *ch == '_';
            let name: String = func.body.get(*at..)?.chars().take_while(is_word).collect();
            let ty = ty.pointee();
            let is_missing = self.lacks_method(ty, &name);
            is_missing.then(|| doubt(format!("{}::{name}", ty.name), file, line(*at)))
        })
    }

    fn lacks_method(&self, ty: &Ty, name: &str) -> bool {
        ty.is_known()
            && matches!(self.symbols.method(Some(ty), name), Callee::Unknown)
            && self.lacks_in_type(&ty.name, name)
    }
}

fn doubt(name: String, file: Option<&str>, line: usize) -> Doubt {
    Doubt {
        name,
        why: Why::Missing,
        file: file.map(str::to_string),
        line,
    }
}

/// Whether a trait of another crate, or its `derive`, may give a value a method of this name.
fn gives(of: &str, name: &str) -> bool {
    match of {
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

// ---- what gives names out of sight ----

#[derive(Default)]
struct Made {
    /// The modules in which a macro is called that may declare anything.
    modules: BTreeSet<String>,
    /// The traits that are written for a type, or derived, by their last names.
    traits: BTreeMap<String, BTreeSet<String>>,
    /// The items behind a `derive` or an attribute of another crate, by their modules. It may make
    /// something that is called after them: `ConfigBuilder`.
    behind_macros: BTreeSet<(String, String)>,
}

impl Made {
    /// Whether a macro may declare something of this name in a module.
    fn may_make(&self, module: &str, name: &str) -> bool {
        let is_after = |(of, item): &(String, String)| of == module && name.contains(item);
        self.modules.contains(module) || self.behind_macros.iter().any(is_after)
    }

    fn read(&mut self, program: &Program, module: &str) {
        for item in &program.items {
            let texts = match item {
                Item::RawRust { text, .. } => text.clone(),
                Item::LinearStruct(decl, _) | Item::EffectStruct(decl) => decl.raw_struct.clone(),
                Item::ImplBlock(block) => format!("{} {{}}", block.header),
                Item::ModInline { name, program, .. } => {
                    self.read(program, &submodule(module, name));
                    continue;
                }
                _ => continue,
            };
            let mut inner = Makers { module, made: self };
            if let Ok(file) = syn::parse_file(&texts) {
                inner.visit_file(&file);
            }
        }
    }
}

/// Whether an attribute is one that rustc or rsfx has, and makes nothing.
fn is_of_rustc(attr: &syn::Attribute) -> bool {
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
    let first = attr.path().segments.first();
    first.is_some_and(|first| KNOWN.contains(&first.ident.to_string().as_str()))
}

struct Makers<'a> {
    module: &'a str,
    made: &'a mut Made,
}

impl Makers<'_> {
    fn derives(&mut self, name: &syn::Ident, attrs: &[syn::Attribute]) {
        for attr in attrs.iter().filter(|attr| attr.path().is_ident("derive")) {
            let read = attr.parse_args_with(
                syn::punctuated::Punctuated::<syn::Path, syn::Token![,]>::parse_terminated,
            );
            let traits = read.into_iter().flatten();
            let traits = traits.filter_map(|path| names_of(&path).pop());
            let traits: Vec<String> = traits.collect();
            // One of another crate gives whatever it is asked for.
            if traits.iter().any(|of| gives(of, "")) {
                self.behind_macro(name);
            }
            let known = self.made.traits.entry(name.to_string()).or_default();
            known.extend(traits);
        }
        if attrs.iter().any(|attr| !is_of_rustc(attr)) {
            self.behind_macro(name);
        }
    }

    fn behind_macro(&mut self, name: &syn::Ident) {
        let item = (self.module.to_string(), name.to_string());
        self.made.behind_macros.insert(item);
    }
}

impl<'ast> Visit<'ast> for Makers<'_> {
    fn visit_item_macro(&mut self, item: &'ast syn::ItemMacro) {
        let is_known = ["compile_error", "thread_local"].map(|name| item.mac.path.is_ident(name));
        if item.ident.is_none() && !is_known.contains(&true) {
            self.made.modules.insert(self.module.to_string());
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
            self.made.traits.entry(ty.name).or_default().insert(of);
        }
    }
}

// ---- what a piece of code names ----

#[derive(Default)]
struct Names {
    /// Each with the line it is first on.
    paths: BTreeMap<Vec<String>, usize>,
    /// What it declares itself: variables, type parameters, items.
    own: BTreeSet<String>,
    /// What it declares itself in other ways.
    elsewhere: BTreeSet<String>,
    skips_bodies: bool,
}

impl Names {
    fn declare(&mut self, name: &syn::Ident) {
        self.own.insert(name.to_string());
    }
}

impl<'ast> Visit<'ast> for Names {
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

    // What these name is no name of the code around them.
    fn visit_attribute(&mut self, _: &'ast syn::Attribute) {}
    fn visit_vis_restricted(&mut self, _: &'ast syn::VisRestricted) {}

    fn visit_macro(&mut self, _: &'ast syn::Macro) {}
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::cfg::{Atom, On};
    use crate::domain::cfg_strip::strip;
    use crate::domain::parser::parse_program;

    /// The name that is missing where nothing holds, of a program that has it where `a` does.
    fn without_a(text: &str) -> Option<String> {
        let program = parse_program(text).unwrap();
        let anywhere = Anywhere::of(&program);
        let crates = BTreeSet::from(["known".to_string()]);
        let of = |on: On| missing(&strip(&program, &on).0, &anywhere, Some(&crates));
        let with_a: On = [Atom::new("a", None)].into_iter().collect();
        assert_eq!(of(with_a), None, "{text}");
        of(On::default()).map(|doubt| {
            assert_eq!(doubt.why, Why::Missing);
            doubt.name
        })
    }

    #[test]
    fn a_name_that_another_way_has_is_missing() {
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
            // `FS` and `Fs` are one name, also where the effect is not there.
            (
                "#[cfg(a)] mod m { #[effect] pub trait Fs { fn go(&self); } }\nstruct M;\nfn f() { using FS = M; }"
                    .to_string(),
                "Fs",
            ),
            (
                "fn f() { #[cfg(a)] let n = 1; g(n) }\nfn g(n: u8) {}".to_string(),
                "n",
            ),
            // A `safe fn` is a name, and its head names types, as of one without `safe`.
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
        ] {
            assert_eq!(without_a(&text).as_deref(), Some(name), "{text}");
        }
    }

    #[test]
    fn a_name_that_may_come_from_elsewhere_is_not() {
        let of_t = "struct T;\n#[cfg(a)] impl T { fn go(&self) {} fn to_string(&self) {} }\n";
        for text in [
            // What does not hang on it, or is asked for in the same ways.
            "mod m { pub fn go() {} }\nfn f() { m::go() }".to_string(),
            "#[cfg(a)] fn go() {}\n#[cfg(a)] fn f() { go() }".to_string(),
            "#[cfg(a)] fn go() {}\n#[cfg(not(a))] fn go() {}\nfn f() { go() }".to_string(),
            "#[cfg(a)] fn go() {}\nfn f() { #[cfg(a)] go(); }".to_string(),
            // One that no way has is for rustc to say.
            "#[cfg(a)] fn other() {}\nfn f() { go() }".to_string(),
            // A name of its own.
            "#[cfg(a)] fn go() {}\nfn f(go: fn()) { go() }".to_string(),
            "#[cfg(a)] struct T;\nfn f<T>(t: T) {}".to_string(),
            // Another crate, or a macro, may bring it.
            "#[cfg(a)] fn go() {}\nuse known::*;\nfn f() { go() }".to_string(),
            "#[cfg(a)] mod known { pub fn go() {} }\nfn f() { known::go() }".to_string(),
            "#[cfg(a)] fn go() {}\nmake!(go);\nfn f() { go() }".to_string(),
            "#[cfg(a)] struct TBuilder;\n#[derive(known::Builder)] struct T;\nfn f(b: TBuilder) {}"
                .to_string(),
            "#[cfg(a)] struct TBuilder;\n#[known::builder] struct T;\nfn f(b: TBuilder) {}"
                .to_string(),
            // So may a trait give a method.
            format!("{of_t}#[cfg(not(a))] impl other::Goes for T {{}}\nfn f(t: &T) {{ t.go() }}"),
            format!(
                "{of_t}#[cfg(not(a))] impl std::ops::Deref for T {{}}\nfn f(t: &T) {{ t.go() }}"
            ),
            format!(
                "{of_t}#[cfg(not(a))] impl std::fmt::Display for T {{}}\nfn f(t: &T) {{ t.to_string() }}"
            ),
        ] {
            assert_eq!(without_a(&text), None, "{text}");
        }
        // What is not called after it comes from no such macro.
        let text = "#[cfg(a)] mod imp { pub fn go() {} }\n#[derive(known::Serialize)] #[must_use] struct T;\nfn f() { imp::go() }";
        assert_eq!(without_a(text).as_deref(), Some("imp::go"));
        // One of which rsfx knows that it gives something else does not.
        let text = format!("{of_t}impl Clone for T {{}}\nfn f(t: &T) {{ t.go() }}");
        assert_eq!(without_a(&text).as_deref(), Some("T::go"));
    }
}
