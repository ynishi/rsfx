//! Where a static contract attribute holds: on a `mod` it reaches every function, method and
//! nested submodule, those of an external `mod sub;` file among them; on a function or `impl`
//! method it reaches that one.

use std::collections::BTreeSet;

use crate::domain::ast::{Attr, FnDecl, Item, ModuleContract, Program};
use crate::domain::symbols::{Placed, submodule};

/// The part of a program one rule holds in.
pub struct RuleScope {
    modules: BTreeSet<String>,
    function_mark: fn(&Attr) -> bool,
    is_empty: bool,
}

impl RuleScope {
    /// Reads the scope from the program: `module_mark` says whether a `mod` carries the rule,
    /// `function_mark` whether an attribute of a function does.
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

    /// Whether the rule holds for this piece of code.
    pub fn covers(&self, placed: &Placed<'_>) -> bool {
        self.modules.contains(&placed.module) || is_marked(&placed.func, self.function_mark)
    }

    /// Whether the rule holds nowhere. A check that has an opt-out still has to look at the
    /// opt-outs then.
    pub fn is_empty(&self) -> bool {
        self.is_empty
    }
}

/// Whether any function or `impl` method of the program answers `pred`.
pub fn any_function(program: &Program, pred: impl Fn(&FnDecl) -> bool) -> bool {
    some_function(program, &pred)
}

fn some_function(program: &Program, pred: &dyn Fn(&FnDecl) -> bool) -> bool {
    program.items.iter().any(|item| match item {
        Item::Function(func) => pred(func),
        Item::ImplBlock(block) => block.methods.iter().any(pred),
        Item::ModInline { program, .. } => some_function(program, pred),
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
                &submodule(module, name),
                marked || mark(contract),
                mark,
                out,
            );
        }
    }
}
