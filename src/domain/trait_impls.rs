//! Finds each `impl` of `Drop`, `Clone` or `Copy` for a `#[linear]` struct, wherever it is: in a
//! module, inside a function or a constant, or among the members of another `impl`. The callers
//! report it: [`effect_check`](crate::domain::effect_check) reports `Clone` and `Copy`
//! ([`E0202`](crate::domain::code::RsfxCode::E0202)), and [`ghost`](crate::domain::ghost) reports
//! `Drop` ([`E0205`](crate::domain::code::RsfxCode::E0205)).
//!
//! ```text
//! impl Trait for Type
//!        |        +---- enclosing blocks, then the module ---> a `#[linear]` struct
//!        +------------- enclosing blocks, then the module ---> a standard library trait, not one
//!                                                             that the program declares
//! ```
//!
//! The program is given expanded, so an `impl` that a macro of the program generates is found, unless
//! the macro is called in a function body. Not found either is an `impl` for a `type` alias that
//! resolves to its own parameter, as `Id<Proof>` with `type Id<T> = T;`.

use std::collections::{BTreeSet, HashMap};

use syn::visit::Visit;

use crate::domain::ast::{FnDecl, Item, LinearMark, MemberExpansion, Program};
use crate::domain::body::parse_body;
use crate::domain::symbols::{
    Found, Imports, MAX_STEPS, Symbols, TypeAt, idents_of, is_param_alias, macro_at, names_of,
    submodule,
};
use crate::domain::word::{Word, is_name};

/// A standard library trait that affects whether a value is duplicated or dropped.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StdTrait {
    Drop,
    Clone,
    Copy,
}

impl StdTrait {
    const ALL: [Self; 3] = [Self::Drop, Self::Clone, Self::Copy];

    /// The name by which every module has the trait in scope.
    pub fn name(self) -> &'static str {
        match self {
            Self::Drop => "Drop",
            Self::Clone => "Clone",
            Self::Copy => "Copy",
        }
    }

    /// The module of `std` and `core` that declares it.
    fn std_module(self) -> &'static str {
        match self {
            Self::Drop => "ops",
            Self::Clone => "clone",
            Self::Copy => "marker",
        }
    }

    /// Whether it duplicates a value.
    pub fn duplicates_value(self) -> bool {
        match self {
            Self::Clone | Self::Copy => true,
            Self::Drop => false,
        }
    }

    fn by_name(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|of| of.name() == name)
    }
}

/// An `impl` of one of these traits for a `#[linear]` struct.
#[derive(Debug, Clone)]
pub struct TraitImpl {
    pub of: StdTrait,
    /// The struct.
    pub name: Word,
    pub mark: LinearMark,
    /// The line of the `impl`.
    pub line: usize,
    pub file: Option<String>,
    /// The macro of the program that it was expanded from.
    pub expanded_from: Option<Word>,
}

/// Returns each `impl` of one of these traits for a `#[linear]` struct, wherever it is.
pub fn impls_for_linear(program: &Program, symbols: &Symbols) -> Vec<TraitImpl> {
    let mut found = Vec::new();
    if symbols.has_marked() {
        collect_impls(program, "", symbols, &mut found);
    }
    found
}

/// The standard traits that an attribute derives, by itself or under a `cfg_attr`. `found` returns
/// what a path resolves to where the attribute is. A trait of the program does not shadow a macro,
/// so a path names the derive macro of a trait if its last segment does, or if a `use` resolves it
/// to the standard trait.
pub fn derived_by(attr: &syn::Meta, found: &impl Fn(&[Word]) -> Vec<Found>) -> Vec<StdTrait> {
    let of_path = |names: Vec<Word>| {
        let by_name = names.last().and_then(|last| StdTrait::by_name(last.key()));
        by_name.or_else(|| found(&names).iter().find_map(|found| of_std(&found.path)))
    };
    let derived = derives_in(attr).into_iter();
    derived.filter_map(of_path).collect()
}

/// The paths of the derive macros that an attribute names, by itself or under a `cfg_attr`.
pub fn derives_in(attr: &syn::Meta) -> Vec<Vec<Word>> {
    type Metas = syn::punctuated::Punctuated<syn::Meta, syn::Token![,]>;
    let syn::Meta::List(list) = attr else {
        return Vec::new();
    };
    let is_derive = is_name(&list.path, "derive");
    if !is_derive && !is_name(&list.path, "cfg_attr") {
        return Vec::new();
    }
    // rustc reports what cannot be parsed.
    let Ok(given) = list.parse_args_with(Metas::parse_terminated) else {
        return Vec::new();
    };
    if is_derive {
        given.iter().map(|one| names_of(one.path())).collect()
    } else {
        // The first argument of a `cfg_attr` is its predicate.
        given.iter().skip(1).flat_map(derives_in).collect()
    }
}

/// The methods that the derive macro of the standard library of this name gives to a type (`None`:
/// the standard library has no derive macro of the name).
pub fn derived_methods(name: &str) -> Option<&'static [&'static str]> {
    Some(match name {
        "Clone" => &["clone", "clone_from"],
        "Debug" => &["fmt"],
        "Hash" => &["hash", "hash_slice"],
        "PartialEq" => &["eq", "ne"],
        "PartialOrd" => &["partial_cmp", "lt", "le", "gt", "ge"],
        "Ord" => &["cmp", "max", "min", "clamp"],
        "Copy" | "Default" | "Eq" => &[],
        _ => return None,
    })
}

/// Whether the attributes of a type may give it an `impl Clone`: one derives it, or one of another
/// crate names the trait, as `#[derivative(Clone)]` does. `found` as in [`derived_by`].
pub fn may_derive_clone(attrs: &[syn::Attribute], found: &impl Fn(&[Word]) -> Vec<Found>) -> bool {
    attrs.iter().any(|attr| {
        let mut names = Vec::new();
        if let syn::Meta::List(list) = &attr.meta {
            idents_of(list.tokens.clone(), &mut names);
        }
        names.iter().any(|name| name == StdTrait::Clone.name())
            || derived_by(&attr.meta, found).contains(&StdTrait::Clone)
    })
}

/// The trait that a path into `std` or `core` names.
fn of_std(path: &[Word]) -> Option<StdTrait> {
    let (root, inside) = path.split_first()?;
    if !matches!(root.key(), "std" | "core") {
        return None;
    }
    match inside {
        [parent, name] => StdTrait::by_name(name.key()).filter(|of| parent == of.std_module()),
        [prelude, _, name] if prelude == "prelude" => StdTrait::by_name(name.key()),
        _ => None,
    }
}

fn collect_impls(program: &Program, module: &str, symbols: &Symbols, found: &mut Vec<TraitImpl>) {
    let impls = |first: usize| Impls {
        first,
        module: module.to_string(),
        file: symbols.file_of(module),
        symbols,
        scopes: Vec::new(),
        expanded_from: None,
        members_from: &[],
        found: Vec::new(),
    };
    for item in &program.items {
        match item {
            Item::RawRust {
                text,
                span,
                expanded_from,
                members_from,
                ..
            } => {
                let impls = Impls {
                    expanded_from: expanded_from.as_ref(),
                    members_from,
                    ..impls(span.line)
                };
                found.extend(impls.in_text(text));
            }
            Item::Function(func) => found.extend(impls(func.body_span.line).in_body(func)),
            Item::ImplBlock(block) => {
                let header = format!("{} {{}}", block.header);
                found.extend(impls(block.span.line).in_text(&header));
                for func in &block.methods {
                    found.extend(impls(func.body_span.line).in_body(func));
                }
                for member in &block.raw_items {
                    let text = format!("impl T {{ {} }}", member.text);
                    let impls = Impls {
                        expanded_from: member.expanded_from.as_ref(),
                        ..impls(member.span.line)
                    };
                    found.extend(impls.in_text(&text));
                }
            }
            Item::ModInline { name, program, .. } => {
                collect_impls(program, &submodule(module, name.key()), symbols, found);
            }
            _ => {}
        }
    }
}

/// The declarations of a block, or of a module nested in a function. The names of a block shadow
/// those of the enclosing blocks and of the module.
#[derive(Default)]
struct Scope {
    uses: Imports,
    /// `type Name = ..;`
    aliases: HashMap<Word, syn::Type>,
    /// Its structs, enums, unions and traits, and the aliases for one of their own type parameters
    /// (`type Same<T> = T;`): the target of those is no item.
    declared: BTreeSet<Word>,
}

impl Scope {
    fn of<'i>(items: impl IntoIterator<Item = &'i syn::Item>) -> Self {
        let mut scope = Self::default();
        for item in items {
            let declared = match item {
                syn::Item::Use(item) => {
                    scope.uses.add(&item.tree, &mut Vec::new());
                    continue;
                }
                syn::Item::Type(item) if is_param_alias(item) => &item.ident,
                syn::Item::Type(item) => {
                    let target = (*item.ty).clone();
                    scope.aliases.insert(Word::of(&item.ident), target);
                    continue;
                }
                syn::Item::Struct(item) => &item.ident,
                syn::Item::Enum(item) => &item.ident,
                syn::Item::Union(item) => &item.ident,
                syn::Item::Trait(item) => &item.ident,
                _ => continue,
            };
            scope.declared.insert(Word::of(declared));
        }
        scope
    }
}

/// The resolution of a path at the location of an `impl`.
enum Resolution<'a> {
    /// A `type` alias declared in a block; its target is resolved in that many outermost scopes.
    Alias(&'a syn::Type, usize),
    /// Another item declared in a block.
    Block,
    /// Not declared in the blocks: this path, to be resolved in the module; with the path of the
    /// `use ..::*` of a block that imports it, if one does.
    Module(Option<&'a [Word]>, Vec<Word>),
}

/// The visitor that finds the `impl`s in a piece of code.
struct Impls<'a> {
    /// The line that the text starts on.
    first: usize,
    /// A module nested in a function gets a name that no program can write: `Symbols` does not
    /// know its contents, and must not confuse it with another module.
    module: String,
    file: Option<&'a str>,
    symbols: &'a Symbols,
    /// The scopes of the enclosing blocks, the innermost last.
    scopes: Vec<Scope>,
    /// The macro that all of the text was expanded from.
    expanded_from: Option<&'a Word>,
    /// The parts of the text that macro calls among the members of a block expanded to.
    members_from: &'a [MemberExpansion],
    found: Vec<TraitImpl>,
}

impl Impls<'_> {
    // Code that does not parse is reported by the check of that code.
    fn in_text(mut self, text: &str) -> Vec<TraitImpl> {
        if let Ok(file) = syn::parse_str::<syn::File>(text) {
            self.visit_file(&file);
        }
        self.found
    }

    fn in_body(mut self, func: &FnDecl) -> Vec<TraitImpl> {
        if let Ok(body) = parse_body(&func.body, 1) {
            self.visit_block(&body.block);
        }
        self.found
    }

    /// Resolves a path, from the innermost of the outermost `blocks` scopes outwards. Everything in
    /// a block, including its glob imports, shadows the enclosing blocks.
    fn resolve(&self, path: &syn::Path, blocks: usize) -> Resolution<'_> {
        let mut names = names_of(path);
        for (at, scope) in self.scopes.iter().enumerate().take(blocks).rev() {
            let used = names.first().and_then(|first| scope.uses.names.get(first));
            if let Some(target) = used {
                names.splice(..1, target.iter().cloned());
            }
            // The target of a `use` in the block may be declared in the same block.
            if let [name] = names.as_slice() {
                if let Some(target) = scope.aliases.get(name) {
                    return Resolution::Alias(target, at + 1);
                }
                if scope.declared.contains(name) {
                    return Resolution::Block;
                }
            }
            // Such a path starts at the module, whatever the blocks declare.
            let first = names.first().map(Word::key);
            if matches!(first, Some("crate" | "self" | "super")) {
                break;
            }
            if used.is_some() {
                continue;
            }
            let mut globs = scope.uses.globs.iter();
            if let Some(glob) = globs.find(|glob| self.glob_provides(glob, &names)) {
                return Resolution::Module(Some(glob), names);
            }
        }
        Resolution::Module(None, names)
    }

    /// Whether the path resolves to a known item through `use glob::*;`.
    fn glob_provides(&self, glob: &[Word], names: &[Word]) -> bool {
        self.symbols.is_own(names, &self.module, Some(glob)) || {
            let found = self.symbols.expand_glob(glob, names, &self.module);
            found.iter().any(|found| of_std(&found.path).is_some())
        }
    }

    /// The standard trait that an `impl` names. A trait declared by the program never counts,
    /// whatever its name.
    fn std_trait(&self, path: &syn::Path) -> Option<StdTrait> {
        let Resolution::Module(glob, names) = self.resolve(path, self.scopes.len()) else {
            return None;
        };
        if self.symbols.is_own(&names, &self.module, glob) {
            return None;
        }
        let found = match glob {
            Some(glob) => self.symbols.expand_glob(glob, &names, &self.module),
            None => self.symbols.expand(&names, &self.module),
        };
        let by_path = found.iter().find_map(|found| of_std(&found.path));
        by_path.or_else(|| {
            found.iter().find_map(|found| match found.path.as_slice() {
                [name] => StdTrait::by_name(name.key()),
                _ => None,
            })
        })
    }

    /// The `#[linear]` struct that a type names, resolved as by [`Self::resolve`]. `steps` bounds a
    /// cycle of `type` aliases.
    fn linear_struct(
        &self,
        ty: &syn::Type,
        blocks: usize,
        steps: usize,
    ) -> Option<(Word, LinearMark)> {
        let path = match ty {
            syn::Type::Paren(inner) => return self.linear_struct(&inner.elem, blocks, steps),
            syn::Type::Path(path) if path.qself.is_none() => &path.path,
            _ => return None,
        };
        let (glob, names) = match self.resolve(path, blocks) {
            Resolution::Alias(target, blocks) => {
                return self.linear_struct(target, blocks, steps.checked_sub(1)?);
            }
            Resolution::Block => return None,
            Resolution::Module(glob, names) => (glob, names),
        };
        match self.symbols.type_at(&names, &self.module, glob) {
            TypeAt::Linear(name, mark) => Some((name, mark)),
            TypeAt::PhantomData | TypeAt::Unit | TypeAt::Other => None,
        }
    }
}

impl<'ast> Visit<'ast> for Impls<'_> {
    fn visit_block(&mut self, block: &'ast syn::Block) {
        let items = block.stmts.iter().filter_map(|stmt| match stmt {
            syn::Stmt::Item(item) => Some(item),
            _ => None,
        });
        self.scopes.push(Scope::of(items));
        syn::visit::visit_block(self, block);
        self.scopes.pop();
    }

    /// A module nested in a function sees none of the enclosing blocks, and its `super` is the
    /// module of the function.
    fn visit_item_mod(&mut self, item: &'ast syn::ItemMod) {
        let Some((_, items)) = &item.content else {
            return;
        };
        let name = Word::of(&item.ident);
        let inside = submodule(&self.module, &format!("{{{}}}", name.key()));
        let module = std::mem::replace(&mut self.module, inside);
        let scopes = std::mem::replace(&mut self.scopes, vec![Scope::of(items)]);
        syn::visit::visit_item_mod(self, item);
        self.module = module;
        self.scopes = scopes;
    }

    fn visit_item_impl(&mut self, block: &'ast syn::ItemImpl) {
        if let Some((_, path, _)) = &block.trait_
            && let Some(of) = self.std_trait(path)
            && let Some((name, mark)) =
                self.linear_struct(&block.self_ty, self.scopes.len(), MAX_STEPS)
        {
            let at = block.impl_token.span;
            let of_member = macro_at(self.members_from, at);
            self.found.push(TraitImpl {
                of,
                name,
                mark,
                line: self.first + at.start().line - 1,
                file: self.file.map(str::to_string),
                expanded_from: self.expanded_from.or(of_member).cloned(),
            });
        }
        syn::visit::visit_item_impl(self, block);
    }
}
