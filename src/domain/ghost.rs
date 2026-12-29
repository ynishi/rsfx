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
//! ```
//!
//! The struct is passed on to Rust as it is, without the mark, and functions still take it as an
//! argument: a type without a size costs nothing there. Verus is given it as any other struct.

use syn::spanned::Spanned;

use crate::domain::ast::{Diagnostic, Item, Program, StructDecl, param_names};
use crate::domain::code::RsfxCode;
use crate::domain::symbols::{Symbols, TypeAt, names_of, submodule};
use crate::domain::trait_impls::{StdTrait, TraitImpl};

/// Report ([`E0205`](crate::domain::code::RsfxCode::E0205)) what a `#[linear(ghost)]` struct holds,
/// or does, at run time. `impls` are the `impl`s for `#[linear]` structs.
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

/// The fields of each ghost.
fn walk(program: &Program, module: &str, symbols: &Symbols, diagnostics: &mut Vec<Diagnostic>) {
    for item in &program.items {
        match item {
            Item::LinearStruct(decl, mark) if mark.ghost => {
                let file = symbols.file_of(module);
                let said = held(decl, module, symbols).into_iter();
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
        said.push(Diagnostic::new(RsfxCode::E0205, message, line));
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
