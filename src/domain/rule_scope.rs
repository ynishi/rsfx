//! The scope of a static contract attribute: on a `mod` it applies to every function, method and
//! nested submodule, including those of an external `mod sub;` file; on a function or `impl`
//! method it applies to that item only.

use std::collections::BTreeSet;

use crate::domain::ast::{Attr, FnDecl, Item, ModuleContract, Program};
use crate::domain::symbols::{Placed, submodule};

/// The part of a program that one rule applies to.
pub struct RuleScope {
    modules: BTreeSet<String>,
    function_mark: fn(&Attr) -> bool,
    is_empty: bool,
}

impl RuleScope {
    /// Computes the scope from the program: `module_mark` tells whether a `mod` has the rule's
    /// attribute, and `function_mark` whether an attribute of a function is the rule's.
    pub fn of(
        program: &Program,
        module_mark: fn(&ModuleContract) -> bool,
        function_mark: fn(&Attr) -> bool,
    ) -> Self {
        let mut modules = BTreeSet::new();
        marked_modules(program, "", false, module_mark, &mut modules);
        let is_empty =
            modules.is_empty() && !any_function(program, |func| is_marked(func, function_mark));
        Self {
            modules,
            function_mark,
            is_empty,
        }
    }

    /// Whether the rule applies to this piece of code.
    pub fn covers(&self, placed: &Placed<'_>) -> bool {
        self.modules.contains(&placed.module) || is_marked(&placed.func, self.function_mark)
    }

    /// Whether the rule applies nowhere. A check that has an opt-out must still check the opt-outs
    /// then.
    pub fn is_empty(&self) -> bool {
        self.is_empty
    }
}

/// Whether any function or `impl` method of the program satisfies `pred`.
fn any_function(program: &Program, pred: impl Fn(&FnDecl) -> bool) -> bool {
    any_function_dyn(program, &pred)
}

fn any_function_dyn(program: &Program, pred: &dyn Fn(&FnDecl) -> bool) -> bool {
    program.items.iter().any(|item| match item {
        Item::Function(func) => pred(func),
        Item::ImplBlock(block) => block.methods.iter().any(pred),
        Item::ModInline { program, .. } => any_function_dyn(program, pred),
        _ => false,
    })
}

fn is_marked(func: &FnDecl, mark: fn(&Attr) -> bool) -> bool {
    func.attrs.iter().any(mark)
}

fn marked_modules(
    program: &Program,
    module: &str,
    marked: bool,
    mark: fn(&ModuleContract) -> bool,
    out: &mut BTreeSet<String>,
) {
    if marked {
        out.insert(module.to_string());
    }
    for item in &program.items {
        if let Item::ModInline {
            name,
            contract,
            program,
            ..
        } = item
        {
            marked_modules(
                program,
                &submodule(module, name.key()),
                marked || mark(contract),
                mark,
                out,
            );
        }
    }
}
