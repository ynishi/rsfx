//! The meaning of `old(..)` in a contract: the value that its expression had before the call.
//! [`resolve`] determines it for every contract at once, on the whole program, and stores it in
//! [`Contract::olds`](crate::domain::ast::Contract::olds) for all code that reads or writes a
//! contract.
//!
//! ```text
//! old(e) --> is `old` of the program? --+-- yes --> a call like any other
//!                                       +-- no  --> can it be a value from before the call?
//!                                                      yes --> `Olds::Before`
//!                                                      no  --> `Olds::Misused` (`E0414`)
//! ```
//!
//! # An `old` of the program
//!
//! The name `old` belongs to the program, and keeps its meaning, if one of these defines it:
//!
//! - an item callable as `old` in the module of the function ([`Symbols::is_called`]), also one
//!   expanded from a macro of the program there. There is one answer for the whole program, not one
//!   per `#[cfg(..)]` configuration
//! - an argument of the function
//! - the contract itself: a pattern, or an item in a block. A `use ..::*` there is not resolved:
//!   it is assumed to import `old`, and if it does not, rustc reports `old` as unresolved
//!
//! Only a plain `old(..)` call is affected: `x.old(..)`, `of::old(..)` and an `old` that is not
//! called are ordinary Rust.
//!
//! # [`E0414`](crate::domain::code::RsfxCode::E0414)
//!
//! | [`Misused`] | how to fix it |
//! |---|---|
//! | `InRequires` | write its expression directly: a `requires` is evaluated before the call |
//! | `NotOne` | give it one expression |
//! | `OfResult` | take `result` out of it: there is none before the call |
//! | `InAnother` | leave out the inner one |
//! | `OfBound` | rename the binding of the contract: the value is evaluated outside of the contract |
//! | `InMacro` | take it out of the macro, whose arguments cannot be read |

use std::collections::BTreeSet;

use proc_macro2::{Delimiter, TokenStream, TokenTree};
use syn::spanned::Spanned;
use syn::visit::Visit;

use crate::domain::ast::{ContractKind, FnDecl, Item, Misused, Old, Olds, Program};
use crate::domain::flow::names_in_format;
use crate::domain::macro_args::{Matches, macro_args, matches_args};
use crate::domain::macros::Configured;
use crate::domain::symbols::{Symbols, foreign_item, params_of, submodule};
use crate::domain::verus_lower::names;
use crate::domain::word::{Word, is_name};

/// Resolves the `old(..)`s of every contract. Runs once, on the whole program, after the names of
/// its effects are resolved.
pub fn resolve(program: &mut Program) {
    if !mentions_old(program) {
        return;
    }
    let symbols = Symbols::of(&Configured::of(program, None));
    resolve_in(program, "", &symbols);
}

/// Whether any contract mentions `old`.
fn mentions_old(program: &Program) -> bool {
    let has = |func: &FnDecl| {
        let mut contracts = func.contracts.iter();
        contracts.any(|contract| names(&contract.expr, &Word::from_source(Old::WORD)))
    };
    program.items.iter().any(|item| match item {
        Item::Function(func) => has(func),
        Item::ImplBlock(block) => block.methods.iter().any(has),
        Item::ModInline { program, .. } => mentions_old(program),
        _ => false,
    })
}

fn resolve_in(program: &mut Program, module: &str, symbols: &Symbols) {
    let is_of_program = symbols.is_called(&Word::from_source(Old::WORD), module);
    for item in &mut program.items {
        match item {
            Item::ModInline { name, program, .. } => {
                resolve_in(program, &submodule(module, name.key()), symbols);
            }
            Item::Function(func) if !is_of_program => resolve_function(func),
            Item::ImplBlock(block) if !is_of_program => {
                block.methods.iter_mut().for_each(resolve_function);
            }
            _ => {}
        }
    }
}

fn resolve_function(func: &mut FnDecl) {
    let mut args = Bound::default();
    for param in params_of(func).typed {
        args.visit_pat(&param.pat);
    }
    let args = args.names;
    if args.contains(&Word::from_source(Old::WORD)) {
        return;
    }
    for contract in &mut func.contracts {
        contract.olds = olds_of(contract.kind, &contract.expr, &args);
    }
}

/// Resolves the `old(..)`s of a contract, when nothing outside of it defines `old`.
fn olds_of(kind: ContractKind, expr: &str, args: &BTreeSet<Word>) -> Olds {
    if !names(expr, &Word::from_source(Old::WORD)) {
        return Olds::default();
    }
    // An expression that does not parse is reported where it is parsed as code.
    let Ok(expr) = syn::parse_str::<syn::Expr>(expr) else {
        return Olds::default();
    };
    let mut bound = Bound::default();
    bound.visit_expr(&expr);
    if bound.has_glob
        || bound.names.contains(&Word::from_source(Old::WORD))
        || bound.items.contains(&Word::from_source(Old::WORD))
    {
        return Olds::default();
    }
    // A pattern that names a constant does not bind it. If a capitalized name is no constant, rustc
    // reports it as unresolved before the call, unless it is an argument.
    let is_capital = |name: &Word| name.key().starts_with(|ch: char| ch.is_uppercase());
    bound
        .names
        .retain(|name| !is_capital(name) || args.contains(name));
    bound.names.append(&mut bound.items);
    let mut finder = Finder {
        kind,
        args,
        bound: &bound.names,
        own: BTreeSet::new(),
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

/// The parsed arguments of a macro.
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
        macro_args(name.key(), mac).map(|exprs| Self { exprs, pat: None })
    }
}

fn name_of(mac: &syn::Macro) -> Word {
    let last = mac.path.segments.last();
    last.map_or_else(Word::default, |last| Word::of(&last.ident))
}

fn is_old(call: &syn::ExprCall) -> bool {
    matches!(&*call.func, syn::Expr::Path(path)
        if path.qself.is_none() && is_name(&path.path, Old::WORD))
}

/// The names that an expression binds, except inside an `old(..)`: those are not visible outside of
/// it, and are bound when it is evaluated.
#[derive(Default)]
struct Bound {
    /// Those of patterns. One that starts with a capital may be a constant.
    names: BTreeSet<Word>,
    /// Those of the functions and values in a block, and the names imported by a `use` there.
    items: BTreeSet<Word>,
    /// Whether it has a `use ..::*`.
    has_glob: bool,
}

impl<'ast> Visit<'ast> for Bound {
    fn visit_pat_ident(&mut self, pat: &'ast syn::PatIdent) {
        self.names.insert(Word::of(&pat.ident));
        syn::visit::visit_pat_ident(self, pat);
    }

    fn visit_item(&mut self, item: &'ast syn::Item) {
        let name = match item {
            syn::Item::Fn(item) => Some(&item.sig.ident),
            syn::Item::Const(item) => Some(&item.ident),
            syn::Item::Static(item) => Some(&item.ident),
            syn::Item::Struct(item) => Some(&item.ident),
            _ => None,
        };
        self.items.extend(name.map(Word::of));
        syn::visit::visit_item(self, item);
    }

    fn visit_foreign_item_fn(&mut self, item: &'ast syn::ForeignItemFn) {
        self.items.insert(Word::of(&item.sig.ident));
    }

    fn visit_foreign_item(&mut self, item: &'ast syn::ForeignItem) {
        syn::visit::visit_foreign_item(self, &foreign_item(item));
    }

    fn visit_foreign_item_static(&mut self, item: &'ast syn::ForeignItemStatic) {
        self.items.insert(Word::of(&item.ident));
    }

    fn visit_use_name(&mut self, name: &'ast syn::UseName) {
        self.items.insert(Word::of(&name.ident));
    }

    fn visit_use_rename(&mut self, name: &'ast syn::UseRename) {
        self.items.insert(Word::of(&name.rename));
    }

    fn visit_use_glob(&mut self, _: &'ast syn::UseGlob) {
        self.has_glob = true;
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

/// Visits a contract from start to end and collects each `old(..)`.
struct Finder<'n> {
    kind: ContractKind,
    /// The names of the arguments of the function.
    args: &'n BTreeSet<Word>,
    /// The names that the contract binds outside of an `old(..)`.
    bound: &'n BTreeSet<Word>,
    /// Those that are bound inside the `old(..)` being visited.
    own: BTreeSet<Word>,
    /// Whether the visitor is inside an `old(..)`.
    is_inside: bool,
    before: Vec<Old>,
    /// The first misuse.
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
        let mut own = Bound::default();
        own.visit_expr(inner);
        self.own = own.names;
        self.is_inside = true;
        self.visit_expr(inner);
        self.is_inside = false;
    }

    /// A name in an `old(..)`.
    fn name(&mut self, name: &Word) {
        let is_arg = self.args.contains(name);
        if self.own.contains(name) && !is_arg {
            // If it does not refer to the inner binding, rustc reports it as unresolved.
            return;
        }
        if name == "result" && !is_arg {
            self.misuse(Misused::OfResult);
        } else if self.bound.contains(name) {
            self.misuse(Misused::OfBound(name.written().to_string()));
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
            self.name(&Word::of(name));
        }
        syn::visit::visit_expr_path(self, path);
    }

    fn visit_macro(&mut self, mac: &'ast syn::Macro) {
        let Some(args) = Args::of(mac) else {
            let tokens = mac.tokens.to_string();
            if calls_old(mac.tokens.clone()) {
                self.misuse(match self.kind {
                    ContractKind::Requires => Misused::InRequires,
                    ContractKind::Ensures | ContractKind::Covers => {
                        Misused::InMacro(name_of(mac).written().to_string())
                    }
                });
            } else if self.is_inside {
                let bound = self.bound;
                let result = Word::from_source("result");
                let all = std::iter::once(&result).chain(bound.iter());
                for name in all.filter(|name| names(&tokens, name)) {
                    self.name(name);
                }
            }
            return;
        };
        for expr in &args.exprs {
            // `"{n}"` refers to `n`.
            if let syn::Expr::Lit(text) = expr
                && let syn::Lit::Str(text) = &text.lit
                && self.is_inside
            {
                for name in names_in_format(&text.value()) {
                    self.name(&name);
                }
            }
            self.visit_expr(expr);
        }
    }
}

/// Whether these tokens contain an `old(..)` call.
fn calls_old(tokens: TokenStream) -> bool {
    let tokens: Vec<TokenTree> = tokens.into_iter().collect();
    let punct = |at: Option<usize>, ch: char| {
        let token = at.and_then(|at| tokens.get(at));
        matches!(token, Some(TokenTree::Punct(p)) if p.as_char() == ch)
    };
    tokens.iter().enumerate().any(|(at, token)| match token {
        TokenTree::Group(group) => calls_old(group.stream()),
        TokenTree::Ident(word) if Word::of(word) == Old::WORD => {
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

    /// Resolves the last contract of `fn f` in this program: the expression of each `old(..)`, or
    /// the misuse.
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
    fn each_old_is_found_at_its_position() {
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
            (
                "ensures all.iter().all(|one| *one == 1) || old(all.iter().any(|one| *one == 1))",
                &["all.iter().any(|one| *one == 1)"],
            ),
            (
                "ensures old(all.iter().any(|result| *result == 1))",
                &["all.iter().any(|result| *result == 1)"],
            ),
            ("ensures either!(all.old(1), all::old(1))", &[]),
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
    fn a_misused_old_reports_why() {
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
                "ensures all.iter().all(|n| old(all.iter().any(|n| *n == 1)))",
                bound("n"),
            ),
            (
                "ensures all.iter().all(|one| old(either!(one => 1)))",
                bound("one"),
            ),
            ("ensures old(either!(result => 1))", Misused::OfResult),
            (
                "ensures either!(0..old(*n) => 1)",
                Misused::InMacro("either".to_string()),
            ),
            (
                "ensures ({ use a::twice; old(twice(*n)) == 1 })",
                bound("twice"),
            ),
            (
                "ensures ({ const MOST: u32 = 1; old(MOST) == 1 })",
                bound("MOST"),
            ),
            (
                "ensures either!(*n => old(*n))",
                Misused::InMacro("either".to_string()),
            ),
            // The first is reported.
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
            "static old: fn(u32) -> u32 = twice;",
            "const old: fn(u32) -> u32 = twice;",
            "unsafe extern \"C\" { safe fn old(n: u32) -> u32; }",
            "unsafe extern \"C\" { fn old(n: u32) -> u32; }",
            "mod a { pub static old: fn(u32) -> u32 = super::twice; }\nuse a::*;",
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
        for there in [
            "use a::old;",
            "use a::twice as old;",
            "use a::{b::*, c};",
            "fn old(n: u32) -> u32 { n }",
            "static old: fn(u32) -> u32 = twice;",
            "unsafe extern \"C\" { safe fn old(n: u32) -> u32; }",
        ] {
            let contract = format!("ensures ({{ {there} old(*n) == 1 }})");
            assert_eq!(of(&contract), Ok(vec![]), "{contract}");
        }
        let argument = "fn f(old: fn(u32) -> u32) ensures old(1) == 1 {}";
        assert_eq!(read(argument), Ok(vec![]));
    }

    #[test]
    fn readers_of_a_contract_see_the_expression_of_old() {
        let program = "fn f(n: &mut u32) ensures *n == old(\n*n,) + 1 { *n += 1; }";
        let program = parse_program(program).unwrap();
        let Item::Function(func) = &program.items[0] else {
            panic!("{program:?}");
        };
        let contract = &func.contracts[0];
        assert_eq!(contract.expr_without_old(), "*n ==    (\n*n ) + 1");
        assert_eq!(contract.expr_without_old().len(), contract.expr.len());
    }
}
