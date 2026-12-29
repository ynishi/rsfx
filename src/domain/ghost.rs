//! `#[linear(ghost)]`: a linear struct that holds nothing at run time, such as the proof that a
//! step was taken. Each value is used once, as of any `#[linear]` struct (`flow`); that there is
//! nothing in it is checked here ([`E0205`](crate::domain::code::RsfxCode::E0205)).
//!
//! ```text
//! #[linear(ghost)] struct Checked;                        nothing in it
//! #[linear(ghost)] struct Checked(());                    only its own module, and those inside of it, can make one
//! #[linear(ghost)] struct Checked<T>(PhantomData<T>);     of a type
//! #[linear(ghost)] struct Both { a: Checked, b: Done }    of other ghosts
//! #[linear(ghost)] struct Checked { at: u64 }             E0205
//! impl Drop for Checked { .. }                            E0205: it would run
//!
//! mod check { #[linear(ghost)] pub struct Checked; }      W0407: `Checked` can be written outside of `check`
//! ```
//!
//! A ghost that is made without the step it stands for proves nothing. So one that is seen outside
//! of its module has to have a field that is not
//! ([`W0407`](crate::domain::code::RsfxCode::W0407)). Where anyone may make one, as of a mark that
//! something is still to be done, a `pub fn` of the module says so. Not looked at are:
//!
//! - one at the root of a crate: a private field of it is seen in every module, too, and which
//!   other crates may make one is not asked;
//! - other ways to make one, which are written on purpose, such as a `derive(Default)`, and
//!   `unsafe` code.
//!
//! The struct is passed on to Rust as it is, without the mark, and functions still take it as an
//! argument: a type without a size costs nothing there. Verus is given it as any other struct.

use syn::spanned::Spanned;

use crate::domain::ast::{Diagnostic, Item, Program, StructDecl, param_names};
use crate::domain::code::RsfxCode;
use crate::domain::symbols::{Symbols, TypeAt, names_of, seen_in, submodule};
use crate::domain::trait_impls::{StdTrait, TraitImpl};

/// Report ([`E0205`](crate::domain::code::RsfxCode::E0205)) what a `#[linear(ghost)]` struct holds,
/// or does, at run time, and warn ([`W0407`](crate::domain::code::RsfxCode::W0407)) of one that can
/// be made outside of its module. `impls` are the `impl`s for `#[linear]` structs.
pub fn check_ghosts(
    program: &Program,
    symbols: &Symbols,
    impls: &[TraitImpl],
    diagnostics: &mut Vec<Diagnostic>,
) {
    if symbols.has_ghosts() {
        walk(program, "", symbols, diagnostics);
    }
    let run = impls
        .iter()
        .filter(|one| one.of == StdTrait::Drop && one.mark.ghost);
    diagnostics.extend(run.map(|one| {
        let message = format!(
            "ghost `{}` has an `impl Drop`, which runs: a `#[linear(ghost)]` struct is nothing at run time",
            one.name
        );
        Diagnostic::new(RsfxCode::E0205, message, one.line).in_file(one.file.as_deref())
    }));
}

/// What is said of each ghost by itself.
fn walk(program: &Program, module: &str, symbols: &Symbols, diagnostics: &mut Vec<Diagnostic>) {
    for item in &program.items {
        match item {
            Item::LinearStruct(decl, mark) if mark.ghost => {
                let file = symbols.file_of(module);
                // One that cannot be read is said by rustc.
                let Ok(read) = syn::parse_str::<syn::ItemStruct>(&decl.raw_struct) else {
                    continue;
                };
                let said = held(decl, &read, module, symbols);
                let said = said.into_iter().chain(open(decl, &read, module));
                diagnostics.extend(said.map(|said| said.in_file(file)));
            }
            Item::ModInline { name, program, .. } => {
                walk(program, &submodule(module, name), symbols, diagnostics);
            }
            _ => {}
        }
    }
}

/// The fields of a ghost that are something at run time.
fn held(
    decl: &StructDecl,
    read: &syn::ItemStruct,
    module: &str,
    symbols: &Symbols,
) -> Vec<Diagnostic> {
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
        said.push(Diagnostic::new(RsfxCode::E0205, message, line));
    }
    said
}

/// Said of a ghost that can be made outside of its module: it is seen there, and so is each of its
/// fields.
fn open(decl: &StructDecl, read: &syn::ItemStruct, module: &str) -> Option<Diagnostic> {
    let is_seen_outside = |vis: &syn::Visibility| seen_in(vis, module) != module;
    if !is_seen_outside(&read.vis) || !read.fields.iter().all(|field| is_seen_outside(&field.vis)) {
        return None;
    }
    let name = &decl.name;
    let instead = match read.fields.is_empty() {
        true => format!("give it a private field (`struct {name}(());`)"),
        false => "make one of its fields private".to_string(),
    };
    let message = format!(
        "ghost `{name}` can be made outside of its module `{module}`, so having one proves nothing: {instead}"
    );
    let line = decl.span.line + read.struct_token.span().start().line - 1;
    Some(Diagnostic::new(RsfxCode::W0407, message, line))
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
                && match symbols.type_at(&names, module, None) {
                    TypeAt::Unit => true,
                    TypeAt::Linear(_, mark) => mark.ghost,
                    TypeAt::Std(path) => path == "marker::PhantomData",
                    TypeAt::Other => false,
                }
        }
        _ => false,
    }
}
