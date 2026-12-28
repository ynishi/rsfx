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

use syn::spanned::Spanned;

use crate::domain::ast::{Diagnostic, Item, Program, StructDecl, param_names};
use crate::domain::symbols::{Symbols, Ty, submodule};

/// Report (`E0205`) what a `#[linear(ghost)]` struct holds, or does, at run time.
pub fn check_ghosts(program: &Program, symbols: &Symbols, diagnostics: &mut Vec<Diagnostic>) {
    if !symbols.ghosts.is_empty() {
        walk(program, "", symbols, diagnostics);
    }
}

fn walk(program: &Program, module: &str, symbols: &Symbols, diagnostics: &mut Vec<Diagnostic>) {
    for item in &program.items {
        let said = match item {
            Item::LinearStruct(decl, mark) if mark.ghost => held(decl, module, symbols),
            Item::RawRust { text, span, .. } => drops_in(text, span.line, module, symbols),
            Item::ImplBlock(block) => {
                let text = format!("{} {{}}", block.header);
                drops_in(&text, block.span.line, module, symbols)
            }
            Item::ModInline { name, program, .. } => {
                walk(program, &submodule(module, name), symbols, diagnostics);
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
    let written = Ty::of(ty);
    if params.contains(&written.name) {
        return false;
    }
    let ty = symbols.settle(written, module);
    let is_unit = ty.is_tuple() && ty.args.is_empty();
    let is_phantom = ty.name == "PhantomData" && !symbols.types.contains(&ty.name);
    !ty.by_ref && (is_unit || is_phantom || symbols.ghosts.contains(&ty.name))
}

/// Each `impl Drop` for a ghost.
fn drops_in(text: &str, first: usize, module: &str, symbols: &Symbols) -> Vec<Diagnostic> {
    // What cannot be read is said by the check of its code.
    let items = syn::parse_str::<syn::File>(text).map_or_else(|_| Vec::new(), |file| file.items);
    let mut said = Vec::new();
    for item in items {
        let syn::Item::Impl(block) = item else {
            continue;
        };
        let of_drop = block.trait_.as_ref().is_some_and(|(_, path, _)| {
            let last = path.segments.last();
            last.is_some_and(|last| last.ident == "Drop")
        });
        let ty = symbols.settle(Ty::of(&block.self_ty), module);
        if of_drop && symbols.ghosts.contains(&ty.name) {
            let message = format!(
                "ghost `{}` has an `impl Drop`, which runs: a `#[linear(ghost)]` struct is nothing at run time",
                ty.name
            );
            let line = first + block.impl_token.span.start().line - 1;
            said.push(Diagnostic::new("E0205", message, line));
        }
    }
    said
}
