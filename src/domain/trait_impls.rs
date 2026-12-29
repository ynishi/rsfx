//! Each `impl` of `Drop`, `Clone` or `Copy` for a `#[linear]` struct, wherever it stands: in a
//! module, inside of a function or a constant, or among the members of another `impl`. What it
//! means is said by who asks: [`effect_check`](crate::domain::effect_check) of `Clone` and `Copy`
//! ([`E0202`](crate::domain::code::RsfxCode::E0202)), [`ghost`](crate::domain::ghost) of `Drop`
//! ([`E0205`](crate::domain::code::RsfxCode::E0205)).
//!
//! ```text
//! impl Trait for Type
//!        |        +---- the blocks around, then the module ---> a `#[linear]` struct
//!        +------------- the blocks around, then the module ---> a trait of Rust, not one of its own
//! ```
//!
//! Not seen are:
//!
//! - an `impl` that a `macro_rules!` writes: to expand a macro is the work of rustc;
//! - an `impl` for a `type` that stands for its own parameter, as `Id<Proof>` with
//!   `type Id<T> = T;`.

use std::collections::{BTreeSet, HashMap};

use syn::visit::Visit;

use crate::domain::ast::{FnDecl, Item, LinearMark, Program};
use crate::domain::body::parse_body;
use crate::domain::symbols::{Imports, MOST_STEPS, Symbols, TypeAt, names_of, submodule};

/// A trait of the standard library that says what may become of a value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StdTrait {
    Drop,
    Clone,
    Copy,
}

impl StdTrait {
    const ALL: [Self; 3] = [Self::Drop, Self::Clone, Self::Copy];

    /// Every module has the trait by this name.
    pub fn name(self) -> &'static str {
        match self {
            Self::Drop => "Drop",
            Self::Clone => "Clone",
            Self::Copy => "Copy",
        }
    }

    /// The module of `std` and `core` it is in.
    fn home(self) -> &'static str {
        match self {
            Self::Drop => "ops",
            Self::Clone => "clone",
            Self::Copy => "marker",
        }
    }

    /// Whether it makes a second value of a first.
    pub fn makes_a_second(self) -> bool {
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
    pub name: String,
    pub mark: LinearMark,
    /// That of the `impl`.
    pub line: usize,
    pub file: Option<String>,
}

/// Each `impl` of one of these traits for a `#[linear]` struct, wherever it stands.
pub fn impls_for_linear(program: &Program, symbols: &Symbols) -> Vec<TraitImpl> {
    let mut found = Vec::new();
    if symbols.has_marked() {
        walk(program, "", symbols, &mut found);
    }
    found
}

/// The trait whose `derive` a path names. It names a macro, which no trait of the program hides:
/// it is one by its last name, or where a `use` leads from it to the trait of Rust.
pub fn derived(path: &syn::Path, module: &str, symbols: &Symbols) -> Option<StdTrait> {
    let names = names_of(path);
    let by_name = names.last().and_then(|last| StdTrait::by_name(last));
    by_name.or_else(|| {
        let found = symbols.expand(&names, module);
        found.iter().find_map(|found| of_std(&found.path))
    })
}

/// The trait a path into `std` or `core` leads to.
fn of_std(path: &[String]) -> Option<StdTrait> {
    let (root, inside) = path.split_first()?;
    if !matches!(root.as_str(), "std" | "core") {
        return None;
    }
    match inside {
        [home, name] => StdTrait::by_name(name).filter(|of| of.home() == home),
        [prelude, _, name] if prelude == "prelude" => StdTrait::by_name(name),
        _ => None,
    }
}

fn walk(program: &Program, module: &str, symbols: &Symbols, found: &mut Vec<TraitImpl>) {
    let impls = |first: usize| Impls {
        first,
        module: module.to_string(),
        file: symbols.file_of(module),
        symbols,
        scopes: Vec::new(),
        found: Vec::new(),
    };
    for item in &program.items {
        match item {
            Item::RawRust { text, span, .. } => found.extend(impls(span.line).in_text(text)),
            Item::Function(func) => found.extend(impls(func.body_span.line).in_body(func)),
            Item::ImplBlock(block) => {
                let header = format!("{} {{}}", block.header);
                found.extend(impls(block.span.line).in_text(&header));
                for func in &block.methods {
                    found.extend(impls(func.body_span.line).in_body(func));
                }
                for member in &block.raw_items {
                    let text = format!("impl T {{ {} }}", member.text);
                    found.extend(impls(member.span.line).in_text(&text));
                }
            }
            Item::ModInline { name, program, .. } => {
                walk(program, &submodule(module, name), symbols, found);
            }
            _ => {}
        }
    }
}

/// What a block, or a module inside of a function, declares. The names of a block come before
/// those of the blocks around it and of the module.
#[derive(Default)]
struct Scope {
    uses: Imports,
    /// `type Name = ..;`
    aliases: HashMap<String, syn::Type>,
    /// Its structs, enums, unions and traits.
    declared: BTreeSet<String>,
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
                syn::Item::Type(item) => {
                    let target = (*item.ty).clone();
                    scope.aliases.insert(item.ident.to_string(), target);
                    continue;
                }
                syn::Item::Struct(item) => &item.ident,
                syn::Item::Enum(item) => &item.ident,
                syn::Item::Union(item) => &item.ident,
                syn::Item::Trait(item) => &item.ident,
                _ => continue,
            };
            scope.declared.insert(declared.to_string());
        }
        scope
    }
}

/// Where a path leads from where an `impl` stands.
enum Place<'a> {
    /// To a `type` of a block, whose own names are asked from the first so many scopes.
    Alias(&'a syn::Type, usize),
    /// To what else a block declares.
    Block,
    /// Out of the blocks: this path, asked from the module; with the path of the `use ..::*` of
    /// a block that brings it in, if one does.
    Module(Option<&'a [String]>, Vec<String>),
}

/// Looks for the `impl`s in a piece of code.
struct Impls<'a> {
    /// The line the text starts on.
    first: usize,
    /// A module inside of a function has a name here that no program can write: `Symbols` does
    /// not know what is in it, and must not take it for another.
    module: String,
    file: Option<&'a str>,
    symbols: &'a Symbols,
    /// Those of the blocks around, the innermost last.
    scopes: Vec<Scope>,
    found: Vec<TraitImpl>,
}

impl Impls<'_> {
    // What cannot be read is said by the check of its code.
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

    /// Where a path leads, asked from the innermost of the first `blocks` scopes outwards. All of
    /// a block, also what a `use ..::*` of it brings, comes before the blocks around it.
    fn place_of(&self, path: &syn::Path, blocks: usize) -> Place<'_> {
        let mut names = names_of(path);
        for (at, scope) in self.scopes.iter().enumerate().take(blocks).rev() {
            let used = names.first().and_then(|first| scope.uses.names.get(first));
            if let Some(target) = used {
                names.splice(..1, target.iter().cloned());
            }
            // What a `use` of the block leads to may be declared in it.
            if let [name] = names.as_slice() {
                if let Some(target) = scope.aliases.get(name) {
                    return Place::Alias(target, at + 1);
                }
                if scope.declared.contains(name) {
                    return Place::Block;
                }
            }
            // Such a path is of the module, whatever the blocks have.
            let first = names.first().map(String::as_str);
            if matches!(first, Some("crate" | "self" | "super")) {
                break;
            }
            if used.is_some() {
                continue;
            }
            let mut globs = scope.uses.globs.iter();
            if let Some(glob) = globs.find(|glob| self.is_there(glob, &names)) {
                return Place::Module(Some(glob), names);
            }
        }
        Place::Module(None, names)
    }

    /// Whether `use glob::*;` brings in the path as something that is known.
    fn is_there(&self, glob: &[String], names: &[String]) -> bool {
        self.symbols.is_own(names, &self.module, Some(glob)) || {
            let found = self.symbols.expand_glob(glob, names, &self.module);
            found.iter().any(|found| of_std(&found.path).is_some())
        }
    }

    /// The trait an `impl` names. One of the program is not meant, by whatever name.
    fn trait_at(&self, path: &syn::Path) -> Option<StdTrait> {
        let Place::Module(glob, names) = self.place_of(path, self.scopes.len()) else {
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
                [name] => StdTrait::by_name(name),
                _ => None,
            })
        })
    }

    /// The `#[linear]` struct a type is, asked as [`Self::place_of`] does. `steps` ends a circle
    /// of `type`s.
    fn linear_at(
        &self,
        ty: &syn::Type,
        blocks: usize,
        steps: usize,
    ) -> Option<(String, LinearMark)> {
        let path = match ty {
            syn::Type::Paren(inner) => return self.linear_at(&inner.elem, blocks, steps),
            syn::Type::Path(path) if path.qself.is_none() => &path.path,
            _ => return None,
        };
        let (glob, names) = match self.place_of(path, blocks) {
            Place::Alias(target, blocks) => {
                return self.linear_at(target, blocks, steps.checked_sub(1)?);
            }
            Place::Block => return None,
            Place::Module(glob, names) => (glob, names),
        };
        match self.symbols.type_at(&names, &self.module, glob) {
            TypeAt::Linear(name, mark) => Some((name, mark)),
            TypeAt::Std(_) | TypeAt::Unit | TypeAt::Other => None,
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

    /// A module inside of a function sees nothing of the blocks around it, and `super` is the
    /// module the function is in.
    fn visit_item_mod(&mut self, item: &'ast syn::ItemMod) {
        let Some((_, items)) = &item.content else {
            return;
        };
        let inside = submodule(&self.module, &format!("{{{}}}", item.ident));
        let module = std::mem::replace(&mut self.module, inside);
        let scopes = std::mem::replace(&mut self.scopes, vec![Scope::of(items)]);
        syn::visit::visit_item_mod(self, item);
        self.module = module;
        self.scopes = scopes;
    }

    fn visit_item_impl(&mut self, block: &'ast syn::ItemImpl) {
        if let Some((_, path, _)) = &block.trait_
            && let Some(of) = self.trait_at(path)
            && let Some((name, mark)) =
                self.linear_at(&block.self_ty, self.scopes.len(), MOST_STEPS)
        {
            self.found.push(TraitImpl {
                of,
                name,
                mark,
                line: self.first + block.impl_token.span.start().line - 1,
                file: self.file.map(str::to_string),
            });
        }
        syn::visit::visit_item_impl(self, block);
    }
}
