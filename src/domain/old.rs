//! What an `old(..)` in a contract stands for: the value that what is in it had before the call.
//! [`resolve`] tells it of every contract at once, on the whole program, and keeps it in
//! [`Contract::olds`](crate::domain::ast::Contract::olds) for all who read or write a contract.
//!
//! ```text
//! old(e) --> is `old` of the program? --+-- yes --> a call like any other
//!                                       +-- no  --> can it stand for a value from before?
//!                                                      yes --> `Olds::Before`
//!                                                      no  --> `Olds::Misused` (`E0414`)
//! ```
//!
//! # An `old` of the program
//!
//! The word is of the program, and keeps its meaning, where one of these has it:
//!
//! - what is called by it in the module of the function
//!   ([`Symbols::is_called`]), also what a macro of the program makes there. There is one answer for
//!   the whole program, and not one for each way its `#[cfg(..)]`s can go
//! - an argument of the function
//! - a pattern in the contract
//!
//! Only `old(..)` itself is looked at: `x.old(..)`, `of::old(..)` and an `old` that is not called are
//! Rust like any other.
//!
//! # [`E0414`](crate::domain::code::RsfxCode::E0414)
//!
//! | [`Misused`] | how to mend it |
//! |---|---|
//! | `InRequires` | write what is in it: a `requires` is looked at before the call |
//! | `NotOne` | give it one expression |
//! | `OfResult` | take `result` out of it: there is none before the call |
//! | `InAnother` | leave out the inner one |
//! | `OfBound` | give what the pattern binds another name: the value is found where no pattern is |
//! | `InMacro` | take it out of the macro, whose arguments cannot be read |

use std::collections::BTreeSet;

use proc_macro2::{Delimiter, TokenStream, TokenTree};
use syn::spanned::Spanned;
use syn::visit::Visit;

use crate::domain::ast::{ContractKind, FnDecl, Item, Misused, Old, Olds, Program};
use crate::domain::flow::{Matches, macro_args, matches_args, names_shown};
use crate::domain::macros::expanded;
use crate::domain::symbols::{Symbols, params_of, submodule};
use crate::domain::verus_lower::names;

/// Tells what the `old(..)`s of every contract stand for. Once, on the whole program, when the names
/// of its effects are settled.
pub fn resolve(program: &mut Program) {
    if !has_word(program) {
        return;
    }
    let symbols = Symbols::of(&expanded(program, &Symbols::of(program)));
    resolve_in(program, "", &symbols);
}

/// Whether any contract has the word in it.
fn has_word(program: &Program) -> bool {
    let has = |func: &FnDecl| {
        let mut contracts = func.contracts.iter();
        contracts.any(|contract| names(&contract.expr, Old::WORD))
    };
    program.items.iter().any(|item| match item {
        Item::Function(func) => has(func),
        Item::ImplBlock(block) => block.methods.iter().any(has),
        Item::ModInline { program, .. } => has_word(program),
        _ => false,
    })
}

fn resolve_in(program: &mut Program, module: &str, symbols: &Symbols) {
    let is_of_program = symbols.is_called(Old::WORD, module);
    for item in &mut program.items {
        match item {
            Item::ModInline { name, program, .. } => {
                resolve_in(program, &submodule(module, name), symbols);
            }
            Item::Function(func) if !is_of_program => resolve_of(func),
            Item::ImplBlock(block) if !is_of_program => {
                block.methods.iter_mut().for_each(resolve_of);
            }
            _ => {}
        }
    }
}

fn resolve_of(func: &mut FnDecl) {
    let mut args = Bound::default();
    for param in params_of(func).typed {
        args.visit_pat(&param.pat);
    }
    let args = args.0;
    if args.contains(Old::WORD) {
        return;
    }
    for contract in &mut func.contracts {
        contract.olds = olds_of(contract.kind, &contract.expr, &args);
    }
}

/// What the `old(..)`s of a contract stand for, where the word is of nothing outside of it.
fn olds_of(kind: ContractKind, expr: &str, args: &BTreeSet<String>) -> Olds {
    if !names(expr, Old::WORD) {
        return Olds::default();
    }
    // One that cannot be read is said by who reads it as code.
    let Ok(expr) = syn::parse_str::<syn::Expr>(expr) else {
        return Olds::default();
    };
    let mut bound = Bound::default();
    bound.visit_expr(&expr);
    if bound.0.contains(Old::WORD) {
        return Olds::default();
    }
    // A pattern does not bind the name of a constant. Where it is no constant, rustc finds nothing by
    // that name before the call, unless an argument has it.
    let is_capital = |name: &String| name.starts_with(|ch: char| ch.is_uppercase());
    bound
        .0
        .retain(|name| !is_capital(name) || args.contains(name));
    let mut finder = Finder {
        kind,
        args,
        bound: &bound.0,
        is_inside: false,
        before: Vec::new(),
        misused: None,
    };
    finder.visit_expr(&expr);
    match finder.misused {
        Some(how) => Olds::Misused(how),
        None => Olds::Before(finder.before),
    }
}

/// What stands among the arguments of a macro (`None`: they cannot be read).
struct Args {
    exprs: Vec<syn::Expr>,
    /// Of `matches!`.
    pat: Option<syn::Pat>,
}

impl Args {
    fn of(mac: &syn::Macro) -> Option<Self> {
        let name = name_of(mac);
        if name == "matches" {
            let Matches { value, pat, guard } = matches_args(mac)?;
            return Some(Self {
                exprs: std::iter::once(value).chain(guard).collect(),
                pat: Some(pat),
            });
        }
        macro_args(&name, mac).map(|exprs| Self { exprs, pat: None })
    }
}

fn name_of(mac: &syn::Macro) -> String {
    let last = mac.path.segments.last();
    last.map_or_else(String::new, |last| last.ident.to_string())
}

fn is_old(call: &syn::ExprCall) -> bool {
    matches!(&*call.func, syn::Expr::Path(path)
        if path.qself.is_none() && path.path.is_ident(Old::WORD))
}

/// The names that patterns bind, but for those in an `old(..)`: nothing outside of it sees them, and
/// they are there when it is found. One that starts with a capital may be a constant.
#[derive(Default)]
struct Bound(BTreeSet<String>);

impl<'ast> Visit<'ast> for Bound {
    fn visit_pat_ident(&mut self, pat: &'ast syn::PatIdent) {
        self.0.insert(pat.ident.to_string());
        syn::visit::visit_pat_ident(self, pat);
    }

    fn visit_expr_call(&mut self, call: &'ast syn::ExprCall) {
        if !is_old(call) {
            syn::visit::visit_expr_call(self, call);
        }
    }

    fn visit_macro(&mut self, mac: &'ast syn::Macro) {
        let Some(args) = Args::of(mac) else { return };
        if let Some(pat) = &args.pat {
            self.visit_pat(pat);
        }
        for expr in &args.exprs {
            self.visit_expr(expr);
        }
    }
}

/// Looks for each `old(..)` through a contract, from its start to its end.
struct Finder<'n> {
    kind: ContractKind,
    /// The names of the arguments of the function.
    args: &'n BTreeSet<String>,
    /// The names that the patterns of the contract bind outside of an `old(..)`.
    bound: &'n BTreeSet<String>,
    /// Whether what is looked at stands in an `old(..)`.
    is_inside: bool,
    before: Vec<Old>,
    /// The first that is wrong.
    misused: Option<Misused>,
}

impl Finder<'_> {
    fn misuse(&mut self, how: Misused) {
        self.misused.get_or_insert(how);
    }

    fn old(&mut self, call: &syn::ExprCall) {
        if self.kind == ContractKind::Requires {
            return self.misuse(Misused::InRequires);
        }
        if self.is_inside {
            return self.misuse(Misused::InAnother);
        }
        let mut args = call.args.iter();
        let (Some(inner), None) = (args.next(), args.next()) else {
            return self.misuse(Misused::NotOne);
        };
        let parens = call.paren_token.span;
        self.before.push(Old {
            whole: call.func.span().byte_range().start..parens.close().byte_range().end,
            inner: parens.open().byte_range().end..inner.span().byte_range().end,
        });
        self.is_inside = true;
        self.visit_expr(inner);
        self.is_inside = false;
    }

    /// A name in an `old(..)`.
    fn name(&mut self, name: &str) {
        if name == "result" && !self.args.contains(name) {
            self.misuse(Misused::OfResult);
        } else if self.bound.contains(name) {
            self.misuse(Misused::OfBound(name.to_string()));
        }
    }
}

impl<'ast> Visit<'ast> for Finder<'_> {
    fn visit_expr_call(&mut self, call: &'ast syn::ExprCall) {
        if is_old(call) {
            self.old(call);
        } else {
            syn::visit::visit_expr_call(self, call);
        }
    }

    fn visit_expr_path(&mut self, path: &'ast syn::ExprPath) {
        if self.is_inside
            && path.qself.is_none()
            && let Some(name) = path.path.get_ident()
        {
            self.name(&name.to_string());
        }
        syn::visit::visit_expr_path(self, path);
    }

    fn visit_macro(&mut self, mac: &'ast syn::Macro) {
        let Some(args) = Args::of(mac) else {
            let tokens = mac.tokens.to_string();
            if calls_old(mac.tokens.clone()) {
                self.misuse(match self.kind {
                    ContractKind::Requires => Misused::InRequires,
                    ContractKind::Ensures | ContractKind::Covers => Misused::InMacro(name_of(mac)),
                });
            } else if self.is_inside {
                let bound = self.bound;
                let all = std::iter::once("result").chain(bound.iter().map(String::as_str));
                for name in all.filter(|name| names(&tokens, name)) {
                    self.name(name);
                }
            }
            return;
        };
        for expr in &args.exprs {
            // `"{n}"` speaks of `n`.
            if let syn::Expr::Lit(text) = expr
                && let syn::Lit::Str(text) = &text.lit
                && self.is_inside
            {
                for name in names_shown(&text.value()) {
                    self.name(&name);
                }
            }
            self.visit_expr(expr);
        }
    }
}

/// Whether an `old(..)` stands among these tokens.
fn calls_old(tokens: TokenStream) -> bool {
    let tokens: Vec<TokenTree> = tokens.into_iter().collect();
    let punct = |at: Option<usize>, ch: char| {
        let token = at.and_then(|at| tokens.get(at));
        matches!(token, Some(TokenTree::Punct(p)) if p.as_char() == ch)
    };
    tokens.iter().enumerate().any(|(at, token)| match token {
        TokenTree::Group(group) => calls_old(group.stream()),
        TokenTree::Ident(word) if word == Old::WORD => {
            let (one, two) = (at.checked_sub(1), at.checked_sub(2));
            // `x.old(..)`, and not `0..old(..)`.
            let is_method = punct(one, '.') && !punct(two, '.');
            let is_of_path = punct(one, ':') && punct(two, ':');
            let is_call = matches!(tokens.get(at + 1), Some(TokenTree::Group(args))
                if args.delimiter() == Delimiter::Parenthesis);
            is_call && !is_method && !is_of_path
        }
        _ => false,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::parser::parse_program;

    /// What the last contract of `fn f` stands for in this program: what is in each `old(..)`, or
    /// what is wrong.
    fn read(program: &str) -> Result<Vec<String>, Misused> {
        let program = parse_program(program).unwrap();
        let func = program.items.iter().find_map(|item| match item {
            Item::Function(func) if func.name == "f" => Some(func),
            _ => None,
        });
        let contract = func.unwrap().contracts.last().unwrap();
        match &contract.olds {
            Olds::Before(all) => Ok(all
                .iter()
                .map(|old| {
                    let whole = &contract.expr[old.whole.clone()];
                    assert!(whole.starts_with("old") && whole.ends_with(')'), "{whole}");
                    contract.expr[old.inner.clone()].to_string()
                })
                .collect()),
            Olds::Misused(how) => Err(how.clone()),
        }
    }

    fn of(contract: &str) -> Result<Vec<String>, Misused> {
        read(&format!(
            "fn f(n: &mut u32, all: Vec<u32>) -> Option<u32> {contract} {{ None }}"
        ))
    }

    #[test]
    fn each_old_is_found_where_it_stands() {
        for (contract, inner) in [
            ("ensures *n == old(*n) + 1", &["*n"][..]),
            ("covers *n != old(*n)", &["*n"]),
            (
                "ensures old(*n) < old(all.len() as u32)",
                &["*n", "all.len() as u32"],
            ),
            ("ensures *n == old(*n,)", &["*n"]),
            ("ensures *n == old(\n    *n\n) + 1", &["\n    *n"]),
            ("ensures matches!(result, Some(k) if k == old(*n))", &["*n"]),
            ("ensures all.iter().all(|one| *one >= old(*n))", &["*n"]),
            ("ensures vec![old(*n); 2].len() == 2", &["*n"]),
            ("ensures \"枝\".len() == old(*n) as usize", &["*n"]),
            ("ensures old(n.result) == 1", &["n.result"]),
            (
                "ensures old(all.iter().any(|one| *one == 1))",
                &["all.iter().any(|one| *one == 1)"],
            ),
            (
                "ensures matches!(result, Some(MOST) if old(*n) == MOST) || old(MOST) == 1",
                &["*n", "MOST"],
            ),
            // Rust like any other.
            ("ensures n.old(1) == 1", &[]),
            ("ensures all::old(1) == 1", &[]),
            ("ensures *n == old", &[]),
            ("ensures all.iter().map(|old| old(1)).count() == 1", &[]),
            ("ensures *n == 1", &[]),
        ] {
            let inner: Vec<String> = inner.iter().map(|one| one.to_string()).collect();
            assert_eq!(of(contract), Ok(inner), "{contract}");
        }
    }

    #[test]
    fn an_old_that_stands_for_nothing_says_why() {
        let bound = |name: &str| Misused::OfBound(name.to_string());
        for (contract, how) in [
            ("requires *n == old(*n)", Misused::InRequires),
            ("ensures old() == 1", Misused::NotOne),
            ("ensures old(*n, 1) == 1", Misused::NotOne),
            ("ensures old(result).is_none()", Misused::OfResult),
            ("ensures old(vec![result]).len() == 1", Misused::OfResult),
            ("ensures old(old(*n)) == 1", Misused::InAnother),
            (
                "ensures (match result { Some(n) => n == old(n), None => false })",
                bound("n"),
            ),
            (
                "ensures matches!(result, Some(n) if n == old(n))",
                bound("n"),
            ),
            ("ensures all.iter().all(|n| *n == old(n))", bound("n")),
            (
                "ensures matches!(result, Some(n) if old(format!(\"{n}\")).len() == 1)",
                bound("n"),
            ),
            (
                "ensures all.iter().all(|one| old(all.iter().any(|one| *one == 1)))",
                bound("one"),
            ),
            (
                "ensures either!(*n => old(*n))",
                Misused::InMacro("either".to_string()),
            ),
            // The first is said.
            ("ensures old() == old(result)", Misused::NotOne),
        ] {
            assert_eq!(of(contract), Err(how), "{contract}");
        }
        // An argument may have the name.
        let named = "fn f(result: u32) -> u32 ensures old(result) == 1 { result }";
        assert_eq!(read(named), Ok(vec!["result".to_string()]));
        let capital =
            "fn f(N: u32) -> Option<u32> ensures matches!(result, Some(N) if N == old(N)) { None }";
        assert_eq!(read(capital), Err(bound("N")));
    }

    #[test]
    fn an_old_of_the_program_keeps_its_meaning() {
        let f = "fn f(n: u32) -> u32 ensures old(n) == 1 { n }\n";
        for there in [
            "fn old(n: u32) -> u32 { n }",
            "struct old(u32);",
            "mod a { pub fn old(n: u32) -> u32 { n } }\nuse a::old;",
            "mod a { pub fn old(n: u32) -> u32 { n } }\nuse a::*;",
            "mod a { pub fn past(n: u32) -> u32 { n } }\nuse a::past as old;",
            "enum E { old(u32) }\nuse E::*;",
            "use krate::old;",
            "use krate::old;\nuse krate::*;",
            "mod a { pub use krate::old; }\nuse a::*;",
            "macro_rules! make { ($name:ident) => { fn $name(n: u32) -> u32 { n } }; }\nmake!(old);",
        ] {
            assert_eq!(read(&format!("{f}{there}\n")), Ok(vec![]), "{there}");
        }
        for elsewhere in [
            "mod a { pub fn old(n: u32) -> u32 { n } }",
            "struct S;\nimpl S { fn old(&self) {} }",
            "struct S { old: u32 }",
            "use krate::*;",
            "mod a { use krate::old; }\nuse a::*;",
        ] {
            assert_eq!(
                read(&format!("{f}{elsewhere}\n")),
                Ok(vec!["n".to_string()]),
                "{elsewhere}"
            );
        }
        let argument = "fn f(old: fn(u32) -> u32) ensures old(1) == 1 {}";
        assert_eq!(read(argument), Ok(vec![]));
    }

    #[test]
    fn who_reads_what_it_speaks_of_sees_what_is_in_it() {
        let program = "fn f(n: &mut u32) ensures *n == old(\n*n,) + 1 { *n += 1; }";
        let program = parse_program(program).unwrap();
        let Item::Function(func) = &program.items[0] else {
            panic!("{program:?}");
        };
        let contract = &func.contracts[0];
        assert_eq!(contract.read_through(), "*n ==    (\n*n ) + 1");
        assert_eq!(contract.read_through().len(), contract.expr.len());
    }
}
