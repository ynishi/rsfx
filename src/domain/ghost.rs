//! `#[linear(ghost)]`: a zero-sized linear struct, such as a proof that a step was taken. Each
//! value is consumed once, like a value of any `#[linear]` struct (`flow`); this module checks that
//! the struct is zero-sized ([`E0205`](crate::domain::code::RsfxCode::E0205)).
//!
//! ```text
//! #[linear(ghost)] struct Checked;                        no fields
//! #[linear(ghost)] struct Checked(());                    only its module and nested modules can construct one
//! #[linear(ghost)] struct Checked<T>(PhantomData<T>);     parameterized by a type
//! #[linear(ghost)] struct Both { a: Checked, b: Done }    fields of other ghosts
//! #[linear(ghost)] struct Checked { at: u64 }             E0205
//! impl Drop for Checked { .. }                            E0205: it would run
//!
//! mod check { #[linear(ghost)] pub struct Checked; }      W0407: `Checked` can be constructed outside of `check`
//! ```
//!
//! A ghost that is constructed without the step that it represents proves nothing. So a ghost that
//! is visible outside of its module needs a field that is not
//! ([`W0407`](crate::domain::code::RsfxCode::W0407)). When any code may construct one, such as a
//! marker that something remains to be done, a `pub fn` of the module provides it. Not checked are:
//!
//! - a ghost at the root of a crate: its private fields are visible in every module, too, and
//!   whether other crates can construct one is not checked;
//! - other constructors, which are written on purpose, such as `derive(Default)`, and `unsafe`
//!   code.
//!
//! The struct is passed through to Rust unchanged, without the attribute, and functions still take
//! it as an argument: a zero-sized type costs nothing there. Verus is given it like any other
//! struct.

use syn::spanned::Spanned;

use crate::domain::ast::{Diagnostic, Item, Program, StructDecl, param_names};
use crate::domain::code::RsfxCode;
use crate::domain::symbols::{Symbols, TypeAt, names_of, seen_in, submodule};
use crate::domain::trait_impls::{StdTrait, TraitImpl};
use crate::domain::word::Word;

/// Reports ([`E0205`](crate::domain::code::RsfxCode::E0205)) a `#[linear(ghost)]` struct that has
/// run-time data or behavior, and warns ([`W0407`](crate::domain::code::RsfxCode::W0407)) about one
/// that can be constructed outside of its module. `impls` are the `impl`s for `#[linear]` structs.
pub fn check_ghosts(
    program: &Program,
    symbols: &Symbols,
    impls: &[TraitImpl],
    diagnostics: &mut Vec<Diagnostic>,
) {
    if symbols.has_ghosts() {
        check_structs(program, "", symbols, diagnostics);
    }
    let drops = impls
        .iter()
        .filter(|one| one.of == StdTrait::Drop && one.mark.ghost);
    diagnostics.extend(drops.map(|one| {
        let message = format!(
            "ghost `{}` has an `impl Drop`, but a `#[linear(ghost)]` struct must have no run-time behavior: remove the `impl`",
            one.name.written()
        );
        let diagnostic = Diagnostic::new(RsfxCode::E0205, message, one.line);
        let mut diagnostic = diagnostic.in_file(one.file.as_deref());
        diagnostic.name_macro(one.expanded_from.as_ref().map(Word::written));
        diagnostic
    }));
}

/// Checks each ghost struct by itself.
fn check_structs(
    program: &Program,
    module: &str,
    symbols: &Symbols,
    diagnostics: &mut Vec<Diagnostic>,
) {
    for item in &program.items {
        match item {
            Item::LinearStruct(decl, mark) if mark.ghost => {
                let file = symbols.file_of(module);
                // rustc reports a struct that does not parse.
                let Ok(item) = syn::parse_str::<syn::ItemStruct>(&decl.raw_struct) else {
                    continue;
                };
                let found = sized_fields(decl, &item, module, symbols);
                let found = found
                    .into_iter()
                    .chain(constructible_outside(decl, &item, module));
                diagnostics.extend(found.map(|diagnostic| diagnostic.in_file(file)));
            }
            Item::ModInline { name, program, .. } => {
                check_structs(
                    program,
                    &submodule(module, name.key()),
                    symbols,
                    diagnostics,
                );
            }
            _ => {}
        }
    }
}

/// Reports the fields of a ghost that are not known to be zero-sized.
fn sized_fields(
    decl: &StructDecl,
    item: &syn::ItemStruct,
    module: &str,
    symbols: &Symbols,
) -> Vec<Diagnostic> {
    let params = param_names(&item.generics);
    let mut found = Vec::new();
    for (idx, field) in item.fields.iter().enumerate() {
        if is_zero_sized(&field.ty, &params, module, symbols) {
            continue;
        }
        let name = match &field.ident {
            Some(name) => Word::of(name).written().to_string(),
            None => idx.to_string(),
        };
        let ty = &decl.raw_struct[field.ty.span().byte_range()];
        let message = format!(
            "ghost `{}` holds `{ty}` in `{name}`: a `#[linear(ghost)]` struct must be zero-sized, and may hold only `()`, `PhantomData<..>` and other `#[linear(ghost)]` structs",
            decl.name.written()
        );
        let line = decl.span.line + field.span().start().line - 1;
        found.push(Diagnostic::new(RsfxCode::E0205, message, line));
    }
    found
}

/// Warns about a ghost that can be constructed outside of its module: the struct and all its fields
/// are visible there.
fn constructible_outside(
    decl: &StructDecl,
    item: &syn::ItemStruct,
    module: &str,
) -> Option<Diagnostic> {
    let is_seen_outside = |vis: &syn::Visibility| seen_in(vis, module) != module;
    if !is_seen_outside(&item.vis) || !item.fields.iter().all(|field| is_seen_outside(&field.vis)) {
        return None;
    }
    let name = decl.name.written();
    let fix = match item.fields.is_empty() {
        true => format!("give it a private field (`struct {name}(());`)"),
        false => "make one of its fields private".to_string(),
    };
    let message = format!(
        "ghost `{name}` can be constructed outside of its module `{module}`, so a value of it proves nothing: {fix}"
    );
    let line = decl.span.line + item.struct_token.span().start().line - 1;
    Some(Diagnostic::new(RsfxCode::W0407, message, line))
}

/// Whether this type is known to be zero-sized.
fn is_zero_sized(ty: &syn::Type, params: &[Word], module: &str, symbols: &Symbols) -> bool {
    match ty {
        syn::Type::Paren(inner) => is_zero_sized(&inner.elem, params, module, symbols),
        syn::Type::Tuple(tuple) => tuple.elems.is_empty(),
        syn::Type::Path(path) if path.qself.is_none() => {
            let names = names_of(&path.path);
            let is_param = matches!(names.as_slice(), [name] if params.contains(name));
            !is_param
                && match symbols.type_at(&names, module, None) {
                    TypeAt::Unit => true,
                    TypeAt::Linear(_, mark) => mark.ghost,
                    TypeAt::PhantomData => true,
                    TypeAt::Other => false,
                }
        }
        _ => false,
    }
}
