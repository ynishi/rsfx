//! Marks the places of a property, so that `rsfx test` can say which no input got to: a property
//! that returns before it looks at anything passes, and has said nothing.

use std::collections::BTreeMap;

use syn::spanned::Spanned;
use syn::visit::{self, Visit};

use crate::domain::ast::{Attr, FnDecl, Item, Program};
use crate::domain::body::parse_body;
use crate::domain::leaving::{Leaves, leaves};

/// A place in a property.
#[derive(Debug, Clone)]
pub struct Site {
    pub id: String,
    pub line: usize,
    /// The place that comes before it: the statement before, or what it stands in.
    pub after: Option<String>,
}

/// The places of each property, by its body as it is marked.
pub type Sites = BTreeMap<String, Vec<Site>>;

/// The program with every property marked.
pub fn marked(program: &Program) -> (Program, Sites) {
    let mut program = program.clone();
    let (mut sites, mut next) = (Sites::new(), 0);
    mark_all(&mut program, &mut sites, &mut next);
    (program, sites)
}

fn mark_all(program: &mut Program, sites: &mut Sites, next: &mut usize) {
    let mut mark = |func: &mut FnDecl| {
        if func.attrs.iter().any(Attr::is_property) {
            // One that cannot be read is said by who reads it as code.
            if let Some((body, found)) = mark_body(func, next) {
                func.body = body.clone();
                sites.insert(body, found);
            }
        }
    };
    for item in &mut program.items {
        match item {
            Item::Function(func) => mark(func),
            Item::ImplBlock(block) => block.methods.iter_mut().for_each(&mut mark),
            _ => {}
        }
    }
    for item in &mut program.items {
        if let Item::ModInline { program, .. } = item {
            mark_all(program, sites, next);
        }
    }
}

fn mark_body(func: &FnDecl, next: &mut usize) -> Option<(String, Vec<Site>)> {
    let body = parse_body(&func.body, func.body_span.line).ok()?;
    let mut marks = Marks {
        line: func.body_span.line,
        next,
        after: None,
        sites: Vec::new(),
        edits: Vec::new(),
    };
    marks.visit_block(&body.block);
    let Marks {
        sites, mut edits, ..
    } = marks;
    // Those at one place stay in the order they were made.
    edits.sort_by_key(|(at, _)| *at);
    let mut text = func.body.clone();
    for (at, edit) in edits.into_iter().rev() {
        text.insert_str(at, &edit);
    }
    Some((text, sites))
}

struct Marks<'a> {
    line: usize,
    next: &'a mut usize,
    after: Option<String>,
    sites: Vec<Site>,
    edits: Vec<(usize, String)>,
}

impl Marks<'_> {
    fn site(&mut self, of: &impl Spanned) -> String {
        let id = self.next.to_string();
        *self.next += 1;
        let line = self.line + of.span().start().line - 1;
        self.sites.push(Site {
            id: id.clone(),
            line,
            after: self.after.clone(),
        });
        self.after = Some(id.clone());
        // A text, and no number: those of a property are tried as inputs.
        format!("crate::__rsfx_hit({id:?}); ")
    }
}

impl<'ast> Visit<'ast> for Marks<'_> {
    fn visit_block(&mut self, block: &'ast syn::Block) {
        let around = self.after.clone();
        for statement in &block.stmts {
            if matches!(statement, syn::Stmt::Item(_)) || says_nothing(statement) {
                continue;
            }
            let mark = self.site(statement);
            self.edits.push((statement.span().byte_range().start, mark));
            let here = self.after.clone();
            visit::visit_stmt(self, statement);
            self.after = here;
        }
        self.after = around;
    }

    fn visit_arm(&mut self, arm: &'ast syn::Arm) {
        let around = self.after.clone();
        match &*arm.body {
            syn::Expr::Block(body) if body.label.is_none() && body.attrs.is_empty() => {
                self.visit_block(&body.block)
            }
            body if is_verdict(body) => {}
            body => {
                let mark = self.site(body);
                let place = body.span().byte_range();
                self.edits.push((place.start, format!("{{ {mark}")));
                visit::visit_expr(self, body);
                self.edits.push((place.end, " }".to_string()));
            }
        }
        self.after = around;
    }

    /// What stands in a closure runs when it is called.
    fn visit_expr_closure(&mut self, closure: &'ast syn::ExprClosure) {
        let around = self.after.clone();
        visit::visit_expr_closure(self, closure);
        self.after = around;
    }

    fn visit_item(&mut self, _: &'ast syn::Item) {}
}

fn says_nothing(statement: &syn::Stmt) -> bool {
    match statement {
        syn::Stmt::Expr(expr, _) => is_verdict(expr),
        syn::Stmt::Macro(call) => is_stop(&call.mac),
        _ => false,
    }
}

/// An answer that is there in full (`true`, `return None`) or a stop: where one is not come to,
/// nothing was missed.
fn is_verdict(expr: &syn::Expr) -> bool {
    match expr {
        syn::Expr::Lit(lit) => matches!(lit.lit, syn::Lit::Bool(_)),
        syn::Expr::Path(path) => path.path.is_ident("None"),
        syn::Expr::Tuple(tuple) => tuple.elems.is_empty(),
        syn::Expr::Call(call) => {
            matches!(&*call.func, syn::Expr::Path(path) if path.path.is_ident("Some"))
                && call.args.iter().all(is_verdict)
        }
        syn::Expr::Return(back) => back.expr.as_ref().is_none_or(|expr| is_verdict(expr)),
        syn::Expr::Macro(call) => is_stop(&call.mac),
        syn::Expr::Continue(_) => true,
        syn::Expr::Break(stop) => stop.expr.is_none(),
        _ => false,
    }
}

/// A macro that panics. `bail!` is a place, as `return Err(..)` is: where no input comes to it,
/// that error was not tried.
fn is_stop(call: &syn::Macro) -> bool {
    match leaves(call) {
        Leaves::Panics => true,
        Leaves::ReturnsError | Leaves::MayReturnError | Leaves::GoesOn => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::parser::parse_program;

    #[test]
    fn an_error_that_is_given_back_is_a_place_and_a_panic_is_none() {
        let src = r#"#[property]
fn p(n: u8) -> Result<bool, String> {
    if n == 0 {
        bail!("zero");
    }
    if n == 1 {
        return Err("one".into());
    }
    if n == 2 {
        panic!("two");
    }
    ensure!(n != 3, "three");
    Ok(true)
}
"#;
        let (_, sites) = marked(&parse_program(src).unwrap());
        let lines: Vec<usize> = sites.values().flatten().map(|site| site.line).collect();
        assert_eq!(lines, [3, 4, 6, 7, 9, 12, 13]);
    }
}
