//! Each `impl` of `Drop`, `Clone` or `Copy` for a `#[linear]` struct, wherever it stands: in a
//! module, inside of a function or a constant, or among the members of another `impl`. What it
//! means is said by who asks: [`effect_check`](crate::domain::effect_check) of `Clone` and `Copy`
//! (`E0202`), [`ghost`](crate::domain::ghost) of `Drop` (`E0205`).
//!
//! ```text
//! impl Trait for Type
//!        |        +---- the blocks around, then the module ---> a `#[linear]` struct
//!        +------------- the blocks around, then the module ---> a trait of Rust, not one of its own
//! ```
//!
//! An `impl` that a `macro_rules!` writes is not seen: to expand a macro is the work of rustc.

use std::collections::{BTreeSet, HashMap};

use syn::visit::Visit;

use crate::domain::ast::{FnDecl, Item, LinearMark, Program};
use crate::domain::body::parse_body;
use crate::domain::symbols::{Home, Imports, MOST_STEPS, Symbols, TypeAt, names_of, submodule};

/// A trait of the standard library that says what may become of a value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StdTrait {
    Drop,
    Clone,
    Copy,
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
    names.last().and_then(|last| by_name(last)).or_else(|| {
        let found = symbols.expand(&names, module);
        found.iter().find_map(|found| of_std(&found.path))
    })
}

/// The trait that every module has by this name.
fn by_name(name: &str) -> Option<StdTrait> {
    match name {
        "Drop" => Some(StdTrait::Drop),
        "Clone" => Some(StdTrait::Clone),
        "Copy" => Some(StdTrait::Copy),
        _ => None,
    }
}

/// The trait a path into `std` or `core` leads to.
fn of_std(path: &[String]) -> Option<StdTrait> {
    let (root, inside) = path.split_first()?;
    if !matches!(root.as_str(), "std" | "core") {
        return None;
    }
    let inside: Vec<&str> = inside.iter().map(String::as_str).collect();
    match inside.as_slice() {
        ["ops", name @ "Drop"]
        | ["clone", name @ "Clone"]
        | ["marker", name @ "Copy"]
        | ["prelude", _, name] => by_name(name),
        _ => None,
    }
}

fn walk(program: &Program, module: &str, symbols: &Symbols, found: &mut Vec<TraitImpl>) {
    let impls = |first: usize| Impls {
        first,
        module,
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

/// What a block declares. Its names come before those of the blocks around it and of the module.
#[derive(Default)]
struct Scope {
    uses: Imports,
    /// `type Name = ..;`
    aliases: HashMap<String, syn::Type>,
    /// Its structs, enums and traits.
    declared: BTreeSet<String>,
}

impl Scope {
    fn of(block: &syn::Block) -> Self {
        let mut scope = Self::default();
        for stmt in &block.stmts {
            let syn::Stmt::Item(item) = stmt else {
                continue;
            };
            match item {
                syn::Item::Use(item) => scope.uses.add(&item.tree, &mut Vec::new()),
                syn::Item::Type(item) => {
                    let target = (*item.ty).clone();
                    scope.aliases.insert(item.ident.to_string(), target);
                }
                syn::Item::Struct(item) => {
                    scope.declared.insert(item.ident.to_string());
                }
                syn::Item::Enum(item) => {
                    scope.declared.insert(item.ident.to_string());
                }
                syn::Item::Trait(item) => {
                    scope.declared.insert(item.ident.to_string());
                }
                _ => {}
            }
        }
        scope
    }
}

/// Looks for the `impl`s in a piece of code.
struct Impls<'a> {
    /// The line the text starts on.
    first: usize,
    module: &'a str,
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

    /// The trait an `impl` names. One of the program is not meant, by whatever name.
    fn trait_at(&self, path: &syn::Path) -> Option<StdTrait> {
        let mut names = names_of(path);
        let mut globbed = Vec::new();
        for scope in self.scopes.iter().rev() {
            let used = names.first().and_then(|first| scope.uses.names.get(first));
            if let Some(target) = used {
                names.splice(..1, target.iter().cloned());
            }
            // What a `use` of the block leads to may be declared in it.
            if let [name] = names.as_slice()
                && scope.declared.contains(name)
            {
                return None;
            }
            if used.is_some() {
                continue;
            }
            let globs = scope.uses.globs.iter();
            globbed.extend(globs.map(|glob| [glob.as_slice(), names.as_slice()].concat()));
        }
        let mut found = self.symbols.expand(&names, self.module);
        for through in &globbed {
            found.extend(self.symbols.expand(through, self.module));
        }
        let is_own = found.iter().any(|found| match found.path.as_slice() {
            [name] => self.symbols.is_declared(&found.module, name),
            _ => false,
        });
        if is_own {
            return None;
        }
        let by_path = found.iter().find_map(|found| of_std(&found.path));
        by_path.or_else(|| {
            found.iter().find_map(|found| match found.path.as_slice() {
                [name] => by_name(name),
                _ => None,
            })
        })
    }

    /// The `#[linear]` struct a type is, asked from the innermost of the first `blocks` scopes
    /// outwards, then from the module. `steps` ends a circle of `type`s.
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
        let mut names = names_of(path);
        for (at, scope) in self.scopes.iter().enumerate().take(blocks).rev() {
            let used = names.first().and_then(|first| scope.uses.names.get(first));
            if let Some(target) = used {
                names.splice(..1, target.iter().cloned());
            }
            // What a `use` of the block leads to may be declared in it.
            if let [name] = names.as_slice() {
                if let Some(target) = scope.aliases.get(name) {
                    return self.linear_at(target, at + 1, steps.checked_sub(1)?);
                }
                if scope.declared.contains(name) {
                    return None;
                }
            }
            if used.is_some() {
                continue;
            }
            let globs = scope.uses.globs.iter();
            let own = globs
                .map(|glob| [glob.as_slice(), names.as_slice()].concat())
                .find(|through| {
                    let home = self
                        .symbols
                        .home_of(through, self.module, &Imports::default());
                    matches!(home, Home::Own { .. })
                });
            if let Some(through) = own {
                names = through;
            }
        }
        match self.symbols.type_at(&names, self.module) {
            TypeAt::Linear(name, mark) => Some((name, mark)),
            TypeAt::Std(_) | TypeAt::Unit | TypeAt::Other => None,
        }
    }
}

impl<'ast> Visit<'ast> for Impls<'_> {
    fn visit_block(&mut self, block: &'ast syn::Block) {
        self.scopes.push(Scope::of(block));
        syn::visit::visit_block(self, block);
        self.scopes.pop();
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
                file: self.symbols.file_of(self.module).map(str::to_string),
            });
        }
        syn::visit::visit_item_impl(self, block);
    }
}
