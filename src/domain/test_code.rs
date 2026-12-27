//! The code that is there for `cargo test` alone. `rsfx test` needs it only where it holds
//! something to try: it may read files, or stand on crates that are there for tests.

use syn::parse::Parser;

use crate::domain::ast::{ContractKind, FnDecl, Item, Program};

/// The program without its test code.
pub fn without_tests(program: &Program) -> Program {
    let mut items = Vec::new();
    for item in program.items.iter().filter(|item| !is_test(item)) {
        let mut item = item.clone();
        if let Item::ModInline { program, .. } = &mut item {
            *program = without_tests(program);
        }
        items.push(item);
    }
    Program {
        file: program.file.clone(),
        items,
    }
}

/// Whether its test code holds a property or a function that says what it ensures.
pub fn tests_hold_something_to_try(program: &Program) -> bool {
    program.items.iter().any(|item| match item {
        _ if is_test(item) => holds_something_to_try(item),
        Item::ModInline { program, .. } => tests_hold_something_to_try(program),
        _ => false,
    })
}

fn holds_something_to_try(item: &Item) -> bool {
    let is_tried = |func: &FnDecl| {
        func.attrs
            .lines()
            .any(|line| line.trim().starts_with("#[property"))
            || func
                .contracts
                .iter()
                .any(|one| one.kind == ContractKind::Ensures)
    };
    match item {
        Item::Function(func) => is_tried(func),
        Item::ImplBlock(block) => block.methods.iter().any(is_tried),
        Item::ModInline { program, .. } => program.items.iter().any(holds_something_to_try),
        _ => false,
    }
}

fn is_test(item: &Item) -> bool {
    let read = |attrs: &str| {
        syn::Attribute::parse_outer
            .parse_str(attrs)
            .unwrap_or_default()
    };
    match item {
        Item::ModInline { attrs, .. } | Item::ModDecl { attrs, .. } => are_test(&read(attrs)),
        Item::Function(func) => are_test(&read(&func.attrs)),
        Item::ImplBlock(block) => {
            let head = syn::parse_str::<syn::ItemImpl>(&format!("{} {{}}", block.header));
            head.is_ok_and(|head| are_test(&head.attrs))
        }
        Item::RawRust { text, .. } => {
            // One that cannot be read is an error of rustc.
            let items = syn::parse_file(text)
                .map(|file| file.items)
                .unwrap_or_default();
            !items.is_empty() && items.iter().all(|item| are_test(attrs_of(item)))
        }
        _ => false,
    }
}

fn attrs_of(item: &syn::Item) -> &[syn::Attribute] {
    match item {
        syn::Item::Const(item) => &item.attrs,
        syn::Item::Enum(item) => &item.attrs,
        syn::Item::Fn(item) => &item.attrs,
        syn::Item::Impl(item) => &item.attrs,
        syn::Item::Macro(item) => &item.attrs,
        syn::Item::Static(item) => &item.attrs,
        syn::Item::Struct(item) => &item.attrs,
        syn::Item::Trait(item) => &item.attrs,
        syn::Item::Type(item) => &item.attrs,
        syn::Item::Use(item) => &item.attrs,
        _ => &[],
    }
}

/// Whether what has these attributes is there for tests alone.
fn are_test(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|attr| {
        attr.path().is_ident("test")
            || (attr.path().is_ident("cfg")
                && attr
                    .parse_args::<syn::Meta>()
                    .is_ok_and(|asked| asks_for_test(&asked)))
    })
}

fn asks_for_test(asked: &syn::Meta) -> bool {
    match asked {
        syn::Meta::Path(name) => name.is_ident("test"),
        syn::Meta::List(all) if all.path.is_ident("all") => {
            type Metas = syn::punctuated::Punctuated<syn::Meta, syn::Token![,]>;
            all.parse_args_with(Metas::parse_terminated)
                .is_ok_and(|all| all.iter().any(asks_for_test))
        }
        _ => false,
    }
}
