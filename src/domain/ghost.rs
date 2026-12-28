//! `#[linear(ghost)]`: a linear struct that holds nothing at run time, such as the proof that a
//! step was taken. Each value is used once, as of any `#[linear]` struct (`flow`); that there is
//! nothing in it is checked here (`E0205`).
//!
//! ```text
//! #[linear(ghost)] struct Checked;                        nothing in it
//! #[linear(ghost)] struct Checked(());                    only its own module can make one
//! #[linear(ghost)] struct Checked<T>(PhantomData<T>);     of a type
//! #[linear(ghost)] struct Both { a: Checked, b: Done }    of other ghosts
//! #[linear(ghost)] struct Checked { at: u64 }             E0205
//! impl Drop for Checked { .. }                            E0205: it would run
//! ```
//!
//! The struct is passed on to Rust as it is, without the mark, and functions still take it as an
//! argument: a type without a size costs nothing there. Verus is given it as any other struct.

use std::collections::BTreeSet;

use syn::spanned::Spanned;
use syn::visit::Visit;

use crate::domain::ast::{Diagnostic, FnDecl, Item, Program, StructDecl, param_names};
use crate::domain::body::parse_body;
use crate::domain::symbols::{Symbols, TypeAt, names_of, submodule};

/// Report (`E0205`) what a `#[linear(ghost)]` struct holds, or does, at run time.
pub fn check_ghosts(program: &Program, symbols: &Symbols, diagnostics: &mut Vec<Diagnostic>) {
    if symbols.has_ghosts() {
        let mut own_drops = BTreeSet::new();
        note_own_drops(program, "", &mut own_drops);
        walk(program, "", symbols, &own_drops, diagnostics);
    }
}

/// The modules that declare a trait `Drop` of their own.
fn note_own_drops(program: &Program, module: &str, all: &mut BTreeSet<String>) {
    for item in &program.items {
        match item {
            Item::RawRust { text, .. } => {
                let is_drop = |item: &syn::Item| matches!(item, syn::Item::Trait(item) if item.ident == "Drop");
                if syn::parse_str::<syn::File>(text)
                    .is_ok_and(|file| file.items.iter().any(is_drop))
                {
                    all.insert(module.to_string());
                }
            }
            Item::ModInline { name, program, .. } => {
                note_own_drops(program, &submodule(module, name), all);
            }
            _ => {}
        }
    }
}

fn walk(
    program: &Program,
    module: &str,
    symbols: &Symbols,
    own_drops: &BTreeSet<String>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let drops = |first: usize| Drops {
        first,
        module,
        symbols,
        own_drops,
        said: Vec::new(),
    };
    for item in &program.items {
        let said = match item {
            Item::LinearStruct(decl, mark) if mark.ghost => held(decl, module, symbols),
            Item::RawRust { text, span, .. } => drops(span.line).in_text(text),
            Item::Function(func) => drops(func.body_span.line).in_body(func),
            Item::ImplBlock(block) => {
                let mut said = drops(block.span.line).in_text(&format!("{} {{}}", block.header));
                for func in &block.methods {
                    said.extend(drops(func.body_span.line).in_body(func));
                }
                said
            }
            Item::ModInline { name, program, .. } => {
                let module = submodule(module, name);
                walk(program, &module, symbols, own_drops, diagnostics);
                continue;
            }
            _ => continue,
        };
        let file = symbols.file_of(module);
        diagnostics.extend(said.into_iter().map(|said| said.in_file(file)));
    }
}

/// The fields of a ghost that are something at run time.
fn held(decl: &StructDecl, module: &str, symbols: &Symbols) -> Vec<Diagnostic> {
    // One that cannot be read is said by rustc.
    let Ok(read) = syn::parse_str::<syn::ItemStruct>(&decl.raw_struct) else {
        return Vec::new();
    };
    let params = param_names(&read.generics);
    let mut said = Vec::new();
    for (idx, field) in read.fields.iter().enumerate() {
        if is_nothing(&field.ty, &params, module, symbols) {
            continue;
        }
        let name = match &field.ident {
            Some(name) => name.to_string(),
            None => idx.to_string(),
        };
        let ty = &decl.raw_struct[field.ty.span().byte_range()];
        let message = format!(
            "ghost `{}` holds `{ty}` in `{name}`: a `#[linear(ghost)]` struct is nothing at run time, and may hold only `()`, `PhantomData<..>` and other `#[linear(ghost)]` structs",
            decl.name
        );
        let line = decl.span.line + field.span().start().line - 1;
        said.push(Diagnostic::new("E0205", message, line));
    }
    said
}

/// Whether a value of this type is known to be nothing at run time.
fn is_nothing(ty: &syn::Type, params: &[String], module: &str, symbols: &Symbols) -> bool {
    match ty {
        syn::Type::Paren(inner) => is_nothing(&inner.elem, params, module, symbols),
        syn::Type::Tuple(tuple) => tuple.elems.is_empty(),
        syn::Type::Path(path) if path.qself.is_none() => {
            let names = names_of(&path.path);
            let is_param = matches!(names.as_slice(), [name] if params.contains(name));
            !is_param
                && match symbols.type_at(&names, module) {
                    TypeAt::Unit | TypeAt::Ghost(_) => true,
                    TypeAt::Std(path) => path == "marker::PhantomData",
                    TypeAt::Other => false,
                }
        }
        _ => false,
    }
}

/// Looks for each `impl Drop` for a ghost, also inside of a function or a constant.
struct Drops<'a> {
    /// The line the text starts on.
    first: usize,
    module: &'a str,
    symbols: &'a Symbols,
    own_drops: &'a BTreeSet<String>,
    said: Vec<Diagnostic>,
}

impl Drops<'_> {
    // What cannot be read is said by the check of its code.
    fn in_text(mut self, text: &str) -> Vec<Diagnostic> {
        if let Ok(file) = syn::parse_str::<syn::File>(text) {
            self.visit_file(&file);
        }
        self.said
    }

    fn in_body(mut self, func: &FnDecl) -> Vec<Diagnostic> {
        if let Ok(body) = parse_body(&func.body, 1) {
            self.visit_block(&body.block);
        }
        self.said
    }

    /// Whether a path leads to the `Drop` of Rust, which every module has by its name.
    fn is_drop(&self, path: &syn::Path) -> bool {
        let found = self.symbols.expand(&names_of(path), self.module);
        found.iter().any(|found| match found.path.as_slice() {
            [name] => name == "Drop" && !self.own_drops.contains(&found.module),
            [root, inside @ ..] => {
                matches!(root.as_str(), "std" | "core") && inside == ["ops", "Drop"]
            }
            [] => false,
        })
    }
}

impl<'ast> Visit<'ast> for Drops<'_> {
    fn visit_item_impl(&mut self, block: &'ast syn::ItemImpl) {
        if let Some((_, path, _)) = &block.trait_
            && self.is_drop(path)
            && let syn::Type::Path(ty) = &*block.self_ty
            && let TypeAt::Ghost(name) = self.symbols.type_at(&names_of(&ty.path), self.module)
        {
            let message = format!(
                "ghost `{name}` has an `impl Drop`, which runs: a `#[linear(ghost)]` struct is nothing at run time"
            );
            let line = self.first + block.impl_token.span.start().line - 1;
            self.said.push(Diagnostic::new("E0205", message, line));
        }
        syn::visit::visit_item_impl(self, block);
    }
}
