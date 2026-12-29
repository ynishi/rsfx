//! The code that is there for `cargo test` alone. `rsfx test` needs it only where it holds
//! something to try: it may read files, or stand on crates that are there for tests.

use crate::domain::ast::{Attr, FnDecl, Item, Program};
use crate::domain::cfg::{Atom, Pred, attrs_of, outer};

/// The program without the test code that holds nothing to try, and nothing to try with.
pub fn without_tests(program: &Program) -> Program {
    let mut items = Vec::new();
    // What a mock stands on stands beside it.
    let has_mock = program.mocks.iter().any(|mock| !mock.cfg.is_empty());
    let stays = |item: &Item| match item {
        Item::ModInline { .. } => holds_something_to_try(item),
        Item::Function(func) if func.attrs.iter().any(Attr::is_test) => false,
        _ => has_mock,
    };
    for item in program
        .items
        .iter()
        .filter(|item| !is_test(item) || stays(item))
    {
        let mut item = item.clone();
        if let Item::ModInline { attrs, program, .. } = &mut item {
            let item_attrs = attrs.clone();
            // One that is there for tests stays as it is.
            if !is_test_module(&item_attrs) {
                *program = without_tests(program);
            }
        }
        items.push(item);
    }
    Program {
        file: program.file.clone(),
        items,
        mocks: program.mocks.clone(),
        taken: program.taken.clone(),
    }
}

fn is_test_module(attrs: &str) -> bool {
    are_test(&outer(attrs))
}

/// Whether its test code holds a property, a function that says what it ensures or covers, or a
/// mock.
pub fn tests_hold_something_to_try(program: &Program) -> bool {
    program.mocks.iter().any(|mock| !mock.cfg.is_empty())
        || program.items.iter().any(|item| match item {
            _ if is_test(item) => holds_something_to_try(item),
            Item::ModInline { program, .. } => tests_hold_something_to_try(program),
            _ => false,
        })
}

fn holds_something_to_try(item: &Item) -> bool {
    let is_tried = |func: &FnDecl| func.attrs.iter().any(Attr::is_property) || func.is_tried();
    match item {
        Item::Function(func) => is_tried(func),
        Item::ImplBlock(block) => block.methods.iter().any(is_tried),
        Item::ModInline { program, .. } => {
            !program.mocks.is_empty() || program.items.iter().any(holds_something_to_try)
        }
        _ => false,
    }
}

fn is_test(item: &Item) -> bool {
    match item {
        Item::ModInline { attrs, .. } | Item::ModDecl { attrs, .. } => are_test(&outer(attrs)),
        Item::Function(func) => are_test(&outer(&func.attr_text())),
        Item::ImplBlock(block) => {
            let head = syn::parse_str::<syn::ItemImpl>(&format!("{} {{}}", block.header));
            head.is_ok_and(|head| are_test(&head.attrs))
        }
        Item::RawRust { text, .. } => {
            // One that cannot be read is an error of rustc.
            let items = syn::parse_file(text)
                .map(|file| file.items)
                .unwrap_or_default();
            !items.is_empty() && items.iter().all(|item| are_test(&attrs_of(item)))
        }
        _ => false,
    }
}

/// Whether what has these attributes is there for tests alone.
fn are_test(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|attr| attr.path().is_ident("test"))
        || Pred::of(attrs).needs(&Atom::new("test", None))
}
