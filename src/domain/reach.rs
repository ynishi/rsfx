//! Instruments a property with coverage sites, so that `rsfx test` can report the ones that no
//! input reached: a property that returns before it checks anything passes, and verifies nothing.
//!
//! For `rsfx mutate`, it instruments functions instead, to find the ones that no test runs
//! ([`mark_functions`]).

use std::collections::BTreeMap;

use syn::spanned::Spanned;
use syn::visit::{self, Visit};

use crate::domain::ast::{Attr, FnDecl, Item, Program};
use crate::domain::body::parse_body;
use crate::domain::leaving::{MacroExit, macro_exit};
use crate::domain::mutants::{WrittenFunction, raw_functions};
use crate::domain::word::is_name;

/// A coverage site in a property.
#[derive(Debug, Clone)]
pub struct Site {
    pub id: String,
    pub line: usize,
    /// The preceding site: of the previous statement, or of the enclosing one.
    pub predecessor: Option<String>,
}

/// The sites of each property, keyed by its instrumented body.
pub type Sites = BTreeMap<String, Vec<Site>>;

/// Returns the program with every property instrumented, and their sites.
pub fn marked(program: &Program) -> (Program, Sites) {
    let mut program = program.clone();
    let (mut sites, mut next) = (Sites::new(), 0);
    mark_all(&mut program, &mut sites, &mut next);
    (program, sites)
}

fn mark_all(program: &mut Program, sites: &mut Sites, next: &mut usize) {
    let mut mark = |func: &mut FnDecl| {
        if func.attrs.iter().any(Attr::is_property) {
            // A body that does not parse is reported where it is parsed as code.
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

/// How an instrumented function tells that it was called.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mark {
    /// It records the call and runs as before. A `const fn` cannot do this and gets no mark.
    Record,
    /// It panics; the panic hook of the runner records the call.
    Panic,
}

/// The message with which a function panics, before its number.
pub const PANICKED_IN: &str = "__rsfx_entered ";

/// The functions to instrument, each with the number that the runner reports for it.
#[derive(Debug, Clone)]
pub struct MarkedFunctions<'a> {
    pub functions: Vec<(usize, &'a WrittenFunction)>,
    pub mark: Mark,
}

/// Returns the program with a mark at the start of each of these functions. `program` may be
/// configured: only the functions that are left in it get one. No line moves.
pub fn mark_functions(program: &Program, marked: &MarkedFunctions<'_>) -> Program {
    let mut program = program.clone();
    let is_marked = |function: &WrittenFunction| marked.mark == Mark::Panic || !function.is_const;
    let functions = marked.functions.iter().filter(|(_, one)| is_marked(one));
    let marks = functions.map(|(number, function)| {
        let mark = match marked.mark {
            Mark::Record => format!("crate::__rsfx::__rsfx_enter(\"{number}\"); "),
            Mark::Panic => format!("::core::panic!(\"{PANICKED_IN}{number}\"); "),
        };
        ((function.file.as_str(), function.body.start), mark)
    });
    mark_functions_in(&mut program, "", &marks.collect());
    program
}

/// `marks` has the mark of each function by its file and the position of its body.
fn mark_functions_in(program: &mut Program, file: &str, marks: &BTreeMap<(&str, usize), String>) {
    let file = program.file.clone().unwrap_or_else(|| file.to_string());
    let mark_at = |at: usize| marks.get(&(file.as_str(), at));
    let mark_function = |func: &mut FnDecl| {
        if let Some(mark) = mark_at(func.body_at)
            && let Some(at) = first_statement(&func.body)
        {
            func.body.insert_str(at, mark);
        }
    };
    for item in &mut program.items {
        match item {
            Item::Function(func) => mark_function(func),
            Item::ImplBlock(block) => block.methods.iter_mut().for_each(mark_function),
            Item::RawRust { text, text_at, .. } => {
                // From the last to the first, so that the positions of the others stay valid.
                for func in raw_functions(text).into_iter().rev() {
                    if let Some(mark) = mark_at(*text_at + func.body.start)
                        && let Some(at) = first_statement(&text[func.body.clone()])
                    {
                        text.insert_str(func.body.start + at, mark);
                    }
                }
            }
            Item::EffectTrait(decl) => {
                for nth in (0..decl.methods.len()).rev() {
                    let Some(body) = decl.methods[nth].body_range.clone() else {
                        continue;
                    };
                    let Some(mark) = mark_at(decl.raw_at + body.start) else {
                        continue;
                    };
                    let Some(at) = first_statement(&decl.raw_trait[body.clone()]) else {
                        continue;
                    };
                    decl.raw_trait.insert_str(body.start + at, mark);
                    decl.methods[nth].body_range = Some(body.start..body.end + mark.len());
                    for later in &mut decl.methods[nth + 1..] {
                        later.params_end += mark.len();
                        if let Some(range) = &mut later.body_range {
                            *range = range.start + mark.len()..range.end + mark.len();
                        }
                    }
                }
            }
            Item::ModInline { program, .. } => mark_functions_in(program, &file, marks),
            Item::ModDecl { .. }
            | Item::EffectAlias(_)
            | Item::LinearStruct(..)
            | Item::EffectStruct(_) => {}
        }
    }
}

/// The position of the first statement of a body, or of its `}`. `None`: it does not parse, which is
/// reported where it is parsed as code.
fn first_statement(body: &str) -> Option<usize> {
    let parsed = parse_body(body, 1).ok()?;
    let first = parsed.block.stmts.first();
    let at = first.map_or(body.len() - 1, |first| first.span().byte_range().start);
    // A closure `with |..| ..` starts at its `with`.
    Some(parsed.with_closures.get(&at).copied().unwrap_or(at))
}

fn mark_body(func: &FnDecl, next: &mut usize) -> Option<(String, Vec<Site>)> {
    let body = parse_body(&func.body, func.body_span.line).ok()?;
    let mut marks = Marks {
        line: func.body_span.line,
        next,
        predecessor: None,
        sites: Vec::new(),
        edits: Vec::new(),
    };
    marks.visit_block(&body.block);
    let Marks {
        sites, mut edits, ..
    } = marks;
    // The sort is stable: edits at one offset keep their order.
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
    predecessor: Option<String>,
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
            predecessor: self.predecessor.clone(),
        });
        self.predecessor = Some(id.clone());
        // A string, not a number: the numeric literals of a property are used as inputs.
        format!("crate::__rsfx::__rsfx_hit({id:?}); ")
    }
}

impl<'ast> Visit<'ast> for Marks<'_> {
    fn visit_block(&mut self, block: &'ast syn::Block) {
        let enclosing = self.predecessor.clone();
        for statement in &block.stmts {
            if matches!(statement, syn::Stmt::Item(_)) || is_trivial_statement(statement) {
                continue;
            }
            let mark = self.site(statement);
            self.edits.push((statement.span().byte_range().start, mark));
            let here = self.predecessor.clone();
            visit::visit_stmt(self, statement);
            self.predecessor = here;
        }
        self.predecessor = enclosing;
    }

    fn visit_arm(&mut self, arm: &'ast syn::Arm) {
        let enclosing = self.predecessor.clone();
        match &*arm.body {
            syn::Expr::Block(body) if body.label.is_none() && body.attrs.is_empty() => {
                self.visit_block(&body.block)
            }
            body if is_trivial(body) => {}
            body => {
                let mark = self.site(body);
                let range = body.span().byte_range();
                self.edits.push((range.start, format!("{{ {mark}")));
                visit::visit_expr(self, body);
                self.edits.push((range.end, " }".to_string()));
            }
        }
        self.predecessor = enclosing;
    }

    /// The body of a closure runs when it is called, so its sites do not precede what follows.
    fn visit_expr_closure(&mut self, closure: &'ast syn::ExprClosure) {
        let enclosing = self.predecessor.clone();
        visit::visit_expr_closure(self, closure);
        self.predecessor = enclosing;
    }

    fn visit_item(&mut self, _: &'ast syn::Item) {}
}

fn is_trivial_statement(statement: &syn::Stmt) -> bool {
    match statement {
        syn::Stmt::Expr(expr, _) => is_trivial(expr),
        syn::Stmt::Macro(call) => is_panic(&call.mac),
        _ => false,
    }
}

/// A constant result (`true`, `return None`), a panic, or a `break` or `continue` without a value:
/// not reaching it leaves no code untested.
fn is_trivial(expr: &syn::Expr) -> bool {
    match expr {
        syn::Expr::Lit(lit) => matches!(lit.lit, syn::Lit::Bool(_)),
        syn::Expr::Path(path) => is_name(&path.path, "None"),
        syn::Expr::Tuple(tuple) => tuple.elems.is_empty(),
        syn::Expr::Call(call) => {
            matches!(&*call.func, syn::Expr::Path(path) if is_name(&path.path, "Some"))
                && call.args.iter().all(is_trivial)
        }
        syn::Expr::Return(back) => back.expr.as_ref().is_none_or(|expr| is_trivial(expr)),
        syn::Expr::Macro(call) => is_panic(&call.mac),
        syn::Expr::Continue(_) => true,
        syn::Expr::Break(stop) => stop.expr.is_none(),
        _ => false,
    }
}

/// A macro that panics. `bail!` gets a site, as `return Err(..)` does: if no input reaches it,
/// that error path was not tested.
fn is_panic(call: &syn::Macro) -> bool {
    match macro_exit(call) {
        MacroExit::Panics => true,
        MacroExit::ReturnsError | MacroExit::MayReturnError | MacroExit::Continues => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::mutants::written_functions;
    use crate::domain::parser::parse_program;

    #[test]
    fn a_returned_error_is_a_site_and_a_panic_is_not() {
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

    #[test]
    fn a_mark_is_the_first_statement_of_its_function() {
        let src = "fn plain() -> u8 {\n    // first\n    1\n}
fn empty() {}
const fn constant() -> u8 { 2 }
impl From<u8> for S { fn from(n: u8) -> S { #![allow(unused)] S(n) } }
#[effect]
trait Store { fn get(&self) -> u64 { 3 } fn put(&self, n: u64) -> u64 { n } }
";
        let program = parse_program(src).unwrap();
        let functions = written_functions(&program);
        let marked = |mark: Mark| {
            let functions = functions.iter().enumerate().collect();
            let marked = MarkedFunctions { functions, mark };
            let mut found = String::new();
            for item in mark_functions(&program, &marked).items {
                match item {
                    Item::Function(func) => found.push_str(&format!("{}\n", func.body)),
                    Item::RawRust { text, .. } => found.push_str(&format!("{text}\n")),
                    Item::EffectTrait(decl) => {
                        for method in &decl.methods {
                            let body = method.body_range.clone().unwrap();
                            found.push_str(&format!("{}\n", &decl.raw_trait[body]));
                            assert!(decl.raw_trait[method.params_end..].starts_with(") -> u64"));
                        }
                    }
                    _ => {}
                }
            }
            found
        };
        let recorded = "{\n    // first\n    crate::__rsfx::__rsfx_enter(\"0\"); 1\n}
{crate::__rsfx::__rsfx_enter(\"1\"); }
{ 2 }
impl From<u8> for S { fn from(n: u8) -> S { #![allow(unused)] crate::__rsfx::__rsfx_enter(\"3\"); S(n) } }
{ crate::__rsfx::__rsfx_enter(\"4\"); 3 }
{ crate::__rsfx::__rsfx_enter(\"5\"); n }
";
        assert_eq!(marked(Mark::Record), recorded);
        assert!(marked(Mark::Panic).contains("{ ::core::panic!(\"__rsfx_entered 2\"); 2 }"));
    }
}
