//! The code that is compiled for `cargo test` only. `rsfx test` needs it only where it has
//! something to test: it may read files, or depend on dev-dependencies.

use crate::domain::ast::{Attr, FnDecl, Item, Program};
use crate::domain::cfg::{Atom, Pred, attrs_of, outer};
use crate::domain::generators::has_generator;
use crate::domain::word::is_name;

/// Returns the program without the test code that has no property to test, no mock, and no
/// generator.
pub fn without_tests(program: &Program) -> Program {
    let mut items = Vec::new();
    // A mock or a generator may depend on the test items next to it, so they are kept.
    let is_test_generator = |item: &Item| match item {
        Item::ModInline { .. } => false,
        _ => is_test(item) && has_generator(item),
    };
    let has_test_input = program.mocks.iter().any(|mock| !mock.cfg.is_empty())
        || program.items.iter().any(is_test_generator);
    let is_kept = |item: &Item| match item {
        Item::ModInline { .. } => has_testable_item(item),
        Item::Function(func) if func.attrs.iter().any(Attr::is_test) => false,
        _ => has_test_input,
    };
    for item in program
        .items
        .iter()
        .filter(|item| !is_test(item) || is_kept(item))
    {
        let mut item = item.clone();
        if let Item::ModInline { attrs, program, .. } = &mut item {
            let item_attrs = attrs.clone();
            // A test module is kept as it is.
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
        shadowed_effects: program.shadowed_effects.clone(),
    }
}

fn is_test_module(attrs: &str) -> bool {
    is_cfg_test(&outer(attrs))
}

/// Whether the test code has a property, a function with an `ensures` or a `covers` contract, a
/// mock, or a generator.
pub fn has_testable_test_code(program: &Program) -> bool {
    program.mocks.iter().any(|mock| !mock.cfg.is_empty())
        || program.items.iter().any(|item| match item {
            _ if is_test(item) => has_testable_item(item),
            Item::ModInline { program, .. } => has_testable_test_code(program),
            _ => false,
        })
}

fn has_testable_item(item: &Item) -> bool {
    let is_tested = |func: &FnDecl| func.attrs.iter().any(Attr::is_property) || func.is_tested();
    if has_generator(item) {
        return true;
    }
    match item {
        Item::Function(func) => is_tested(func),
        Item::ImplBlock(block) => block.methods.iter().any(is_tested),
        Item::ModInline { program, .. } => {
            !program.mocks.is_empty() || program.items.iter().any(has_testable_item)
        }
        _ => false,
    }
}

fn is_test(item: &Item) -> bool {
    match item {
        Item::ModInline { attrs, .. } | Item::ModDecl { attrs, .. } => is_cfg_test(&outer(attrs)),
        Item::Function(func) => is_cfg_test(&outer(&func.attr_text())),
        Item::ImplBlock(block) => {
            let head = syn::parse_str::<syn::ItemImpl>(&format!("{} {{}}", block.header));
            head.is_ok_and(|head| is_cfg_test(&head.attrs))
        }
        Item::RawRust { text, .. } => {
            // rustc reports text that does not parse.
            let items = syn::parse_file(text)
                .map(|file| file.items)
                .unwrap_or_default();
            !items.is_empty() && items.iter().all(|item| is_cfg_test(&attrs_of(item)))
        }
        _ => false,
    }
}

/// Whether an item with these attributes is compiled for tests only.
pub fn is_cfg_test(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|attr| is_name(attr.path(), "test"))
        || Pred::of(attrs).needs(&Atom::new("test", None))
}
