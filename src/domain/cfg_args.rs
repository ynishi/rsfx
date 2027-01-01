//! Conditional compilation in the arguments of the macro calls in bodies.
//!
//! rustc passes a `#[cfg(..)]` in an argument on to the macro and evaluates it in the expansion.
//! rsfx also checks an argument where it is written, so what the configuration excludes from the
//! expansion is removed there, as [`strip`](crate::domain::cfg_strip::strip) removes other code:
//!
//! ```text
//! call --> Macros::kind_of --> Standard --> the excluded code is removed, and the calls in the
//!                         |                 arguments are processed in the same way
//!                         --> Own ------> the arguments are expanded with and without it. It is
//!                         |                 removed if both expansions have the same code
//!                         --> NotCode, Unknown --> nothing is removed
//! ```
//!
//! A macro may drop the attribute and keep the code, or choose another rule without that code. So
//! the arguments of an `Own` macro are one unit: all of the excluded code is removed, or none.
//!
//! Code is excluded only if its predicate is known to be false
//! ([`KnownCfg::excludes`]). Processed are the calls in the position of an expression, a statement
//! or a pattern, and not those in a contract.

use std::collections::BTreeSet;
use std::ops::Range;
use std::rc::Rc;

use proc_macro2::{TokenStream, TokenTree};
use syn::parse::Parser;
use syn::spanned::Spanned;
use syn::visit::{self, Visit};

use crate::domain::ast::{Item, Program};
use crate::domain::body::{parse_body, take_blocks};
use crate::domain::cfg::KnownCfg;
use crate::domain::cfg_strip::{CfgCollector, CfgRanges, CfgSpans, blank_ranges, without_ranges};
use crate::domain::changes::{IN_IMPL, in_impl};
use crate::domain::macro_args::{Matches, macro_args, matches_args, takes_pattern};
use crate::domain::macros::{BodyCall, Definition, MacroKind, Macros};
use crate::domain::symbols::{names_of, submodule};
use crate::domain::word::{Word, is_name};

/// The arguments of a macro call, in the first of these forms in which they can be parsed.
enum ReadArgs {
    Exprs(Vec<syn::Expr>),
    Matches(Box<Matches>),
    Stmts(Vec<syn::Stmt>),
    /// The blocks among them, of arguments with a syntax of their own.
    Blocks(Vec<syn::Block>),
}

impl ReadArgs {
    fn of(mac: &syn::Macro) -> Self {
        let name = names_of(&mac.path).pop().unwrap_or_default();
        if takes_pattern(name.key())
            && let Some(matches) = matches_args(mac)
        {
            return Self::Matches(Box::new(matches));
        }
        if let Some(exprs) = macro_args(name.key(), mac) {
            return Self::Exprs(exprs);
        }
        if let Ok(stmts) = syn::Block::parse_within.parse2(mac.tokens.clone()) {
            return Self::Stmts(stmts);
        }
        let mut blocks = Vec::new();
        take_blocks(mac.tokens.clone(), &mut blocks);
        Self::Blocks(blocks)
    }

    fn visit(&self, visitor: &mut impl for<'ast> Visit<'ast>) {
        match self {
            Self::Exprs(all) => all.iter().for_each(|one| visitor.visit_expr(one)),
            Self::Matches(matches) => {
                visitor.visit_expr(&matches.value);
                visitor.visit_pat(&matches.pat);
                matches.guard.iter().for_each(|one| visitor.visit_expr(one));
            }
            Self::Stmts(all) => all.iter().for_each(|one| visitor.visit_stmt(one)),
            Self::Blocks(all) => all.iter().for_each(|one| visitor.visit_block(one)),
        }
    }
}

/// Whether this name is among the tokens.
fn mentions(tokens: &TokenStream, name: &str) -> bool {
    tokens.clone().into_iter().any(|token| match token {
        TokenTree::Group(group) => mentions(&group.stream(), name),
        TokenTree::Ident(ident) => Word::of(&ident) == name,
        _ => false,
    })
}

/// Whether a `cfg` is in the arguments of a macro call in a text. Lexical errors are reported
/// elsewhere.
fn has_cfg_in_args(text: &str) -> bool {
    fn is_in_call(tokens: TokenStream) -> bool {
        let tokens: Vec<TokenTree> = tokens.into_iter().collect();
        tokens.iter().enumerate().any(|(at, token)| {
            let TokenTree::Group(group) = token else {
                return false;
            };
            let is_call = matches!(
                &tokens[..at],
                [.., TokenTree::Ident(_), TokenTree::Punct(mark)] if mark.as_char() == '!'
            );
            is_call && mentions(&group.stream(), "cfg") || is_in_call(group.stream())
        })
    }
    text.contains("cfg") && text.contains('!') && text.parse::<TokenStream>().is_ok_and(is_in_call)
}

/// Visits with `visitor` the arguments of the macro calls that `is_read` accepts, and of the calls
/// in these arguments that it accepts.
struct ArgsVisitor<'a, V> {
    is_read: &'a dyn Fn(&syn::Macro) -> bool,
    visitor: V,
}

impl<V: for<'b> Visit<'b>> ArgsVisitor<'_, V> {
    fn call(&mut self, mac: &syn::Macro) {
        if (self.is_read)(mac) {
            let args = ReadArgs::of(mac);
            args.visit(&mut self.visitor);
            args.visit(self);
        }
    }
}

impl<'ast, V: for<'b> Visit<'b>> Visit<'ast> for ArgsVisitor<'_, V> {
    fn visit_expr_macro(&mut self, node: &'ast syn::ExprMacro) {
        self.call(&node.mac);
    }

    fn visit_stmt_macro(&mut self, node: &'ast syn::StmtMacro) {
        self.call(&node.mac);
    }
}

/// The ranges with a `#[cfg(..)]` in the arguments of a call, and of the calls in them, whichever
/// macros these are of. `text` is the text that the call was parsed from.
pub fn in_args(text: &str, mac: &syn::Macro) -> CfgRanges {
    if !mentions(&mac.tokens, "cfg") {
        return Vec::new();
    }
    let mut args = ArgsVisitor {
        is_read: &|_| true,
        visitor: CfgCollector::new(text),
    };
    args.call(mac);
    args.visitor.cfg_ranges
}

/// The ranges with a `#[cfg(..)]` in the arguments of the calls in a block that `is_standard`
/// accepts, and of such calls in these arguments.
pub fn in_standard_args(
    text: &str,
    block: &syn::Block,
    is_standard: &dyn Fn(&syn::Macro) -> bool,
) -> CfgRanges {
    let mut args = ArgsVisitor {
        is_read: is_standard,
        visitor: CfgCollector::new(text),
    };
    args.visit_block(block);
    args.visitor.cfg_ranges
}

/// The `compile_error!`s in the arguments of a call, if `is_standard` accepts it, and in those of
/// such calls in these arguments.
pub fn compile_errors(
    mac: &syn::Macro,
    is_standard: &dyn Fn(&syn::Macro) -> bool,
) -> Vec<syn::Macro> {
    #[derive(Default)]
    struct Found(Vec<syn::Macro>);

    impl<'ast> Visit<'ast> for Found {
        fn visit_macro(&mut self, mac: &'ast syn::Macro) {
            if is_name(&mac.path, "compile_error") {
                self.0.push(mac.clone());
            }
        }
    }

    if !mentions(&mac.tokens, "compile_error") {
        return Vec::new();
    }
    let mut args = ArgsVisitor {
        is_read: is_standard,
        visitor: Found::default(),
    };
    args.call(mac);
    args.visitor.0
}

/// Walks the macro calls of a text in order, the outermost first, with the macros that are in scope
/// at each.
struct Calls<'a> {
    text: &'a str,
    macros: &'a Macros,
    module: &'a str,
    cfg: &'a KnownCfg,
    /// The macros of the body in scope.
    local: Vec<Rc<Definition>>,
    /// The number of blocks around the current code: outside of any, a `macro_rules!` is one of the
    /// module.
    depth: usize,
    /// What is to be removed from the arguments.
    excluded: CfgRanges,
    /// The `#[cfg(..)]`s in the arguments of the macros of the standard library.
    standard: CfgSpans,
}

impl<'a> Calls<'a> {
    fn new(text: &'a str, macros: &'a Macros, module: &'a str, cfg: &'a KnownCfg) -> Self {
        Self {
            text,
            macros,
            module,
            cfg,
            local: Vec::new(),
            depth: 0,
            excluded: Vec::new(),
            standard: CfgSpans::default(),
        }
    }

    fn is_excluded(&self, node: &impl Spanned) -> bool {
        let at = node.span().byte_range().start;
        self.excluded.iter().any(|(range, _)| range.contains(&at))
    }

    /// Those of the ranges that the configuration excludes.
    fn excluded_among(&self, cfg_ranges: CfgRanges) -> CfgRanges {
        let all = cfg_ranges.into_iter();
        all.filter(|(_, pred)| self.cfg.excludes(pred)).collect()
    }

    fn call(&mut self, mac: &syn::Macro) {
        if self.is_excluded(mac) {
            return;
        }
        let call = BodyCall {
            path: &names_of(&mac.path),
            args: &mac.tokens,
            module: self.module,
            local: &self.local,
        };
        // The macros of the text are in `local` as far as they are in scope.
        let kind = self.macros.kind_of(&call, &BTreeSet::new());
        match kind {
            MacroKind::Standard => {
                let args = ReadArgs::of(mac);
                let mut collector = CfgCollector::new(self.text);
                args.visit(&mut collector);
                let excluded = self.excluded_among(collector.cfg_ranges);
                self.excluded.extend(excluded);
                args.visit(&mut self.standard);
                args.visit(self);
            }
            MacroKind::Own(definition) => self.own_call(mac, &definition),
            MacroKind::NotCode | MacroKind::Unknown => {}
        }
    }

    /// Removes all of the excluded code from the arguments of a macro of the program, if its
    /// expansion is the same without it.
    fn own_call(&mut self, mac: &syn::Macro, definition: &Rc<Definition>) {
        let path = names_of(&mac.path);
        let expand = |args: &TokenStream| {
            let call = BodyCall {
                path: &path,
                args,
                module: self.module,
                local: &self.local,
            };
            self.macros.code_of_call(definition, &call)
        };
        // A call that cannot be expanded is checked by all the rules of its macro, and so are all of
        // its arguments.
        let Ok(code) = expand(&mac.tokens) else {
            return;
        };
        let mut excluded = self.excluded_among(in_args(self.text, mac));
        if !excluded.is_empty() {
            let ranges: Vec<Range<usize>> =
                excluded.iter().map(|(range, _)| range.clone()).collect();
            let without = expand(&without_ranges(&mac.tokens, &ranges));
            let is_same = without
                .is_ok_and(|without| self.macros.have_same_code(&code, &without, self.module));
            if is_same {
                self.excluded.append(&mut excluded);
            }
        }
        self.local.extend(code.defines().iter().cloned());
    }

    /// Visits code whose `macro_rules!`s are in scope only up to its end.
    fn scope(&mut self, visit: impl FnOnce(&mut Self)) {
        let before = self.local.len();
        self.depth += 1;
        visit(self);
        self.depth -= 1;
        self.local.truncate(before);
    }
}

impl<'ast> Visit<'ast> for Calls<'_> {
    fn visit_expr_macro(&mut self, node: &'ast syn::ExprMacro) {
        self.call(&node.mac);
    }

    fn visit_stmt_macro(&mut self, node: &'ast syn::StmtMacro) {
        self.call(&node.mac);
    }

    fn visit_item_macro(&mut self, item: &'ast syn::ItemMacro) {
        if self.depth > 0
            && let Some(name) = &item.ident
            && !self.is_excluded(item)
        {
            let definition = Definition::in_body(name, &item.mac.tokens);
            self.local.push(Rc::new(definition));
        }
    }

    fn visit_block(&mut self, block: &'ast syn::Block) {
        self.scope(|calls| visit::visit_block(calls, block));
    }

    fn visit_item_mod(&mut self, item: &'ast syn::ItemMod) {
        self.scope(|calls| visit::visit_item_mod(calls, item));
    }
}

/// How a text of a program is parsed.
#[derive(Clone, Copy)]
enum Syntax {
    /// A function body, which may use the syntax of rsfx.
    Body,
    Items,
    /// Members of an `impl`.
    Members,
}

/// A text of a program that may have macro calls in bodies.
struct CodeText<'a> {
    text: &'a mut String,
    syntax: Syntax,
    module: &'a str,
    file: Option<&'a str>,
    /// The line on which it starts.
    first: usize,
    /// Whether a macro call in a module, or among the members of a block, expanded to some of it.
    is_expanded: bool,
}

impl CodeText<'_> {
    /// The ranges that `cfg` excludes from the arguments of the macro calls.
    fn excluded(&self, macros: &Macros, cfg: &KnownCfg) -> CfgRanges {
        if !has_cfg_in_args(self.text) {
            return Vec::new();
        }
        // Parse errors are reported elsewhere.
        match self.syntax {
            Syntax::Body => {
                let mut calls = Calls::new(self.text, macros, self.module, cfg);
                if let Ok(body) = parse_body(self.text, 1) {
                    calls.visit_block(&body.block);
                }
                calls.excluded
            }
            Syntax::Items => in_items(self.text, macros, self.module, cfg),
            Syntax::Members => {
                let all = in_items(&in_impl(self.text), macros, self.module, cfg);
                let before = IN_IMPL.len();
                all.into_iter()
                    .map(|(range, pred)| (range.start - before..range.end - before, pred))
                    .collect()
            }
        }
    }
}

fn in_items(text: &str, macros: &Macros, module: &str, cfg: &KnownCfg) -> CfgRanges {
    let mut calls = Calls::new(text, macros, module, cfg);
    if let Ok(file) = syn::parse_file(text) {
        calls.visit_file(&file);
    }
    calls.excluded
}

fn for_each_text(
    program: &mut Program,
    module: &str,
    within: Option<&str>,
    visit: &mut dyn FnMut(CodeText<'_>),
) {
    let file = program.file.as_deref().or(within);
    for item in &mut program.items {
        let mut put = |text, syntax, first, is_expanded| {
            visit(CodeText {
                text,
                syntax,
                module,
                file,
                first,
                is_expanded,
            });
        };
        match item {
            Item::ModInline { name, program, .. } => {
                for_each_text(program, &submodule(module, name.key()), file, visit);
            }
            Item::Function(func) => {
                put(&mut func.body, Syntax::Body, func.body_span.line, false);
            }
            Item::RawRust {
                text,
                span,
                expanded_from,
                members_from,
                ..
            } => {
                let is_expanded = expanded_from.is_some() || !members_from.is_empty();
                put(text, Syntax::Items, span.line, is_expanded);
            }
            Item::EffectTrait(decl) => {
                let is_expanded = !decl.members_from.is_empty();
                let first = decl.span.line;
                put(&mut decl.raw_trait, Syntax::Items, first, is_expanded);
            }
            Item::ImplBlock(block) => {
                for method in &mut block.methods {
                    put(&mut method.body, Syntax::Body, method.body_span.line, false);
                }
                for member in &mut block.raw_items {
                    let is_expanded = member.expanded_from.is_some();
                    let first = member.span.line;
                    put(&mut member.text, Syntax::Members, first, is_expanded);
                }
            }
            Item::LinearStruct(..)
            | Item::EffectStruct(_)
            | Item::EffectAlias(_)
            | Item::ModDecl { .. } => {}
        }
    }
}

/// Whether a `cfg` is in the arguments of a macro call of a program.
pub fn is_in_program(program: &mut Program) -> bool {
    let mut is_found = false;
    for_each_text(program, "", None, &mut |one| {
        is_found = is_found || has_cfg_in_args(one.text);
    });
    is_found
}

/// Removes ranges from a text, which starts on this line of this file.
pub type Remove<'a> = dyn FnMut(&mut String, &CfgRanges, Option<&str>, usize) + 'a;

/// Removes what `cfg` excludes from the arguments of the macro calls of a program with `remove`.
pub fn strip_args(program: &mut Program, macros: &Macros, cfg: &KnownCfg, remove: &mut Remove<'_>) {
    for_each_text(program, "", None, &mut |one| {
        let excluded = one.excluded(macros, cfg);
        remove(one.text, &excluded, one.file, one.first);
    });
}

/// Removes what `cfg` excludes from the arguments of the macro calls in the items and members that
/// macros expanded to. The positions of the other code stay the same.
pub fn strip_expanded(program: &mut Program, macros: &Macros, cfg: &KnownCfg) {
    for_each_text(program, "", None, &mut |one| {
        if one.is_expanded {
            let excluded = one.excluded(macros, cfg);
            blank_ranges(one.text, excluded.into_iter().map(|(range, _)| range));
        }
    });
}

/// The `#[cfg(..)]`s in the arguments of the macros of the standard library in a function body.
pub fn cfgs_in_standard_args(
    body: &str,
    macros: &Macros,
    module: &str,
    cfg: &KnownCfg,
) -> CfgSpans {
    let mut calls = Calls::new(body, macros, module, cfg);
    if has_cfg_in_args(body)
        && let Ok(body) = parse_body(body, 1)
    {
        calls.visit_block(&body.block);
    }
    calls.standard
}
