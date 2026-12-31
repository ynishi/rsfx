//! `#[no_swallow]`: static rejection of silent error-discarding patterns on `Result`
//! ([`E0408`](crate::domain::code::RsfxCode::E0408)), paired with reason-bearing opt-out
//! `#[allow_swallow = "<non-empty reason>"]`
//! ([`E0409`](crate::domain::code::RsfxCode::E0409) /
//! [`W0403`](crate::domain::code::RsfxCode::W0403)).
//!
//! ## Scope and inheritance
//!
//! `#[no_swallow]` may be placed on a `mod` (inheriting to all functions, methods, and nested
//! submodules, including external `mod sub;` files) or on an individual function / `impl` method.
//!
//! Functions inside raw Rust items (e.g. `impl Drop`) inherit module-level `#[no_swallow]` checks,
//! but individual `#[no_swallow]` / `#[allow_swallow = "..."]` attributes on raw Rust items are
//! not read because `symbols::RawCode::method` does not retain item attributes.
//!
//! ## Macro calls
//!
//! The check reads the body with the code of its macro calls in their place
//! ([`ExpandedBody`]). It reports each kind of pattern
//! once for each place in the source. The code of a call that
//! [stays](crate::domain::expanded_body) in the body is not read.
//!
//! Such a call, and one of a macro of another crate, may leave the function. An `Err` arm that ends
//! with one is not reported, and an `#[allow_swallow]` for it is not called unnecessary. If a
//! statement follows the call, it counts as one that continues: otherwise that statement would be
//! unreachable. So do the macros of `log` and `tracing`.
//!
//! ## Diagnostics
//!
//! - [`E0408`](crate::domain::code::RsfxCode::E0408): the forms are `.ok()`,
//!   `.unwrap_or_else(...)`, `.unwrap_or(...)` / `.unwrap_or_default()`,
//!   `let _ = <Result>` / `let _x = <Result>`, `match` with an unpropagated ignored `Err` arm,
//!   and `if let Ok(..) = <Result>` without `else`.
//!   Fix by propagating with `?`, handling the bound error in `Err(e) => ...`, or adding an
//!   explicit `#[allow_swallow = "<non-empty reason>"]` when discarding is justified.
//! - [`E0409`](crate::domain::code::RsfxCode::E0409): an empty or whitespace reason, or malformed
//!   syntax. Fix by writing `#[allow_swallow = "<non-empty reason>"]`.
//! - [`W0403`](crate::domain::code::RsfxCode::W0403): the attribute is outside any
//!   `#[no_swallow]` scope, duplicated on the same function, or on a body with no
//!   error-swallowing pattern. Fix by removing the redundant attribute.

use std::cell::LazyCell;
use std::rc::Rc;

use proc_macro2::Span as ProcSpan;
use syn::spanned::Spanned;
use syn::visit::Visit;

use crate::domain::ast::{Attr, Diagnostic, Program};
use crate::domain::code::RsfxCode;
use crate::domain::contract_check::{ReasonAttr, parse_reason_attr};
use crate::domain::expanded_body::{CodeOfFn, ExpandedBody, Location, TextKind, warn_unread};
use crate::domain::leaving::{MacroExit, is_continuing_in_std, is_logging, macro_exit};
use crate::domain::macro_code::{Members, Method};
use crate::domain::no_alloc::ProgramReturns;
use crate::domain::opt_out::{self, OptOut, OptOutRule};
use crate::domain::rule_scope::{RuleScope, any_function};
use crate::domain::scopes::Scopes;
use crate::domain::symbols::{Home, Placed, Symbols, Ty, names_of};
use crate::domain::types::{self, BodyTypes, ReturnTypes};

/// `#[allow_swallow = "..."]`, the opt-out of `#[no_swallow]`.
const ALLOW_SWALLOW: OptOutRule = OptOutRule {
    attr: "allow_swallow",
    invalid_code: RsfxCode::E0409,
    unneeded_code: RsfxCode::W0403,
};

/// Category of silent `Result` error-swallowing pattern detected under `#[no_swallow]`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SwallowKind {
    /// `.ok()` or `Result::ok(...)`.
    OkMethod,
    /// `.unwrap_or_else(...)` or `Result::unwrap_or_else(...)`.
    UnwrapOrElse,
    /// `.unwrap_or(...)`, `.unwrap_or_default()`, or their `Result::*` UFCS forms.
    UnwrapOr,
    /// `let _ = <Result>` or `let _name = <Result>`.
    LetDiscard,
    /// `match` arm that ignores `Err` without diverging / returning `Err`, or `if let Ok(..) = <Result>` without `else`.
    MatchIgnoreErr,
}

impl SwallowKind {
    fn description(self) -> &'static str {
        match self {
            Self::OkMethod => "cannot discard a `Result` error via `.ok()`",
            Self::UnwrapOrElse => "cannot swallow a `Result` error via `.unwrap_or_else(...)`",
            Self::UnwrapOr => {
                "cannot swallow a `Result` error via `.unwrap_or(...)` or `.unwrap_or_default()`"
            }
            Self::LetDiscard => "cannot discard a `Result` value with `let _ = ...`",
            Self::MatchIgnoreErr => "cannot silently ignore a `Result::Err` branch",
        }
    }
}

/// A single error-swallowing site found inside a function or method body.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SwallowHit {
    pub kind: SwallowKind,
    pub location: Location,
}

/// Parse an outer `#[allow_swallow ...]` attribute.
///
/// Returns `None` for inner attributes, non-`allow_swallow` attributes, or syntactically invalid
/// attributes (which remain in the lowered Rust so `rustc` rejects them).
pub fn parse_allow_swallow(attr: &Attr) -> Option<ReasonAttr> {
    parse_reason_attr(attr, ALLOW_SWALLOW.attr)
}

/// Enforce `#[no_swallow]` ([`E0408`](crate::domain::code::RsfxCode::E0408)) and validate
/// `#[allow_swallow]` ([`E0409`](crate::domain::code::RsfxCode::E0409),
/// [`W0403`](crate::domain::code::RsfxCode::W0403)) across
/// the program, which is given expanded.
pub fn check_no_swallow(program: &Program, symbols: &Symbols, diagnostics: &mut Vec<Diagnostic>) {
    let scope = RuleScope::of(program, |module| module.no_swallow, Attr::is_no_swallow);
    let has_opt_out = any_function(program, |func| {
        func.attrs
            .iter()
            .any(|attr| parse_allow_swallow(attr).is_some())
    });
    if scope.is_empty() && !has_opt_out {
        return;
    }
    let (code, _) = symbols.code_of(program);
    let returns = ProgramReturns::new(code, symbols);
    for placed in returns.iter_placed() {
        if placed.is_contract {
            continue;
        }
        check_fn(placed, scope.covers(placed), symbols, &returns, diagnostics);
    }
}

/// What a scan of a body finds.
#[derive(Debug, Default)]
pub struct Swallows {
    pub hits: Vec<SwallowHit>,
    /// Whether an `Err` arm may discard the error, depending on a macro that is not known.
    pub may_be_more: bool,
}

/// Scans a single function or method body for silent `Result` error-swallowing patterns.
pub fn scan_swallows(
    placed: &Placed<'_>,
    symbols: &Symbols,
    returns: &dyn ReturnTypes,
) -> Swallows {
    // A body that cannot be parsed is reported elsewhere.
    let Some(code) = symbols.expanded_body(placed) else {
        return Swallows::default();
    };
    let block = &code.body.block;
    let mut scanner = SwallowScanner {
        code: CodeOfFn::new(placed, Rc::clone(&code), TextKind::Body),
        reading: types::infer_expanded(&code, placed, symbols, returns),
        symbols,
        members: LazyCell::new(|| {
            Members::of_body(block, Scopes::new(symbols, &placed.module, code.text()))
        }),
        macros: MacroFlows {
            code: &code,
            module: &placed.module,
            symbols,
        },
        found: Swallows::default(),
    };
    scanner.visit_block(block);
    scanner.found
}

fn check_fn(
    placed: &Placed<'_>,
    in_scope: bool,
    symbols: &Symbols,
    returns: &dyn ReturnTypes,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let func = &*placed.func;
    let file = symbols.file_of(&placed.module);

    // `None` out of scope, where the body is not read.
    let found = in_scope.then(|| scan_swallows(placed, symbols, returns));
    let unneeded = match &found {
        None => Some("not in a `#[no_swallow]` scope"),
        Some(found) if found.hits.is_empty() && !found.may_be_more => {
            Some("body contains no error-swallowing pattern")
        }
        Some(_) => None,
    };
    let (name, attrs) = (&func.name, &func.attrs);
    let opt_out = opt_out::check(name, attrs, file, &ALLOW_SWALLOW, unneeded, diagnostics);
    if opt_out == OptOut::Exempt {
        return;
    }

    let Some(found) = found else {
        return;
    };
    warn_unread(placed, symbols, diagnostics);
    for hit in found.hits {
        let message = format!(
            "function `{}` is in a `#[no_swallow]` scope and {}",
            func.name,
            hit.kind.description()
        );
        let Location {
            line, macro_name, ..
        } = hit.location;
        let mut diagnostic = Diagnostic::new(RsfxCode::E0408, message, line).in_file(file);
        diagnostic.name_macro(macro_name.as_deref());
        diagnostics.push(diagnostic);
    }
}

struct SwallowScanner<'a, F> {
    code: CodeOfFn,
    reading: BodyTypes,
    symbols: &'a Symbols,
    /// The functions of the types that the body declares.
    members: LazyCell<Members, F>,
    macros: MacroFlows<'a>,
    found: Swallows,
}

impl<F: FnOnce() -> Members> SwallowScanner<'_, F> {
    /// Adds a hit, unless the same place has one of this kind.
    fn hit(&mut self, kind: SwallowKind, span: ProcSpan) {
        let location = self.code.location(span.byte_range().start);
        let is_same = |hit: &SwallowHit| hit.kind == kind && hit.location.place == location.place;
        if !self.found.hits.iter().any(is_same) {
            self.found.hits.push(SwallowHit { kind, location });
        }
    }

    /// The type whose method is called: that of the receiver, or for a type of the body that does
    /// not have the method, what it dereferences to (`None`: it is not known).
    fn receiver_ty(&self, call: &syn::ExprMethodCall, name: &str) -> Option<Ty> {
        let receivers = &self.reading.receivers;
        let known = receivers.get(&call.method.span().byte_range().start);
        let ty = known.or_else(|| self.reading.expr(call.receiver.span()))?;
        let on = ty.pointee();
        if !matches!(on.home, Home::Body { .. }) {
            return Some(ty.clone());
        }
        match self.members.callee(self.symbols, on, name) {
            Method::OfBody | Method::Provided(_) => Some(ty.clone()),
            Method::Of(target) => Some(target).filter(Ty::is_known),
        }
    }

    fn cond_has_let_ok_on_result(&self, expr: &syn::Expr) -> bool {
        match unwrap_parens(expr) {
            syn::Expr::Let(el) => {
                pat_has_result_variant(&el.pat, "Ok")
                    && is_result(self.reading.expr(el.expr.span()))
            }
            syn::Expr::Binary(eb) if matches!(eb.op, syn::BinOp::And(_)) => {
                self.cond_has_let_ok_on_result(&eb.left)
                    || self.cond_has_let_ok_on_result(&eb.right)
            }
            _ => false,
        }
    }
}

impl<'ast, F: FnOnce() -> Members> Visit<'ast> for SwallowScanner<'_, F> {
    fn visit_expr_method_call(&mut self, call: &'ast syn::ExprMethodCall) {
        let name = call.method.to_string();
        let discards = matches!(
            name.as_str(),
            "ok" | "unwrap_or_else" | "unwrap_or" | "unwrap_or_default"
        );
        let recv_ty = discards.then(|| self.receiver_ty(call, &name)).flatten();
        let recv_ty = recv_ty.as_ref();
        match name.as_str() {
            "ok" if call.args.is_empty() && (recv_ty.is_none() || is_result(recv_ty)) => {
                self.hit(SwallowKind::OkMethod, call.method.span());
            }
            "unwrap_or_else" if call.args.len() == 1 => {
                let is_swallow = if is_result(recv_ty) {
                    true
                } else if recv_ty.is_none() {
                    call.args.first().is_some_and(|arg| {
                        matches!(
                            unwrap_parens(arg),
                            syn::Expr::Closure(cl) if cl.inputs.len() == 1
                        )
                    })
                } else {
                    false
                };
                if is_swallow {
                    self.hit(SwallowKind::UnwrapOrElse, call.method.span());
                }
            }
            "unwrap_or" if call.args.len() == 1 && is_result(recv_ty) => {
                self.hit(SwallowKind::UnwrapOr, call.method.span());
            }
            "unwrap_or_default" if call.args.is_empty() && is_result(recv_ty) => {
                self.hit(SwallowKind::UnwrapOr, call.method.span());
            }
            _ => {}
        }
        syn::visit::visit_expr_method_call(self, call);
    }

    fn visit_expr_call(&mut self, call: &'ast syn::ExprCall) {
        let kind = if call.args.len() == 1 && is_result_ufcs(&call.func, "ok") {
            Some(SwallowKind::OkMethod)
        } else if call.args.len() == 2 && is_result_ufcs(&call.func, "unwrap_or_else") {
            Some(SwallowKind::UnwrapOrElse)
        } else if (call.args.len() == 2 && is_result_ufcs(&call.func, "unwrap_or"))
            || (call.args.len() == 1 && is_result_ufcs(&call.func, "unwrap_or_default"))
        {
            Some(SwallowKind::UnwrapOr)
        } else {
            None
        };
        if let Some(kind) = kind {
            self.hit(kind, call.func.span());
        }
        syn::visit::visit_expr_call(self, call);
    }

    fn visit_local(&mut self, local: &'ast syn::Local) {
        if let Some(init) = &local.init
            && init.diverge.is_none()
            && is_discard_pat(&local.pat)
            && (is_result(self.reading.expr(init.expr.span()))
                || is_result(self.reading.pat(inner_pat_span(&local.pat))))
        {
            self.hit(SwallowKind::LetDiscard, local.pat.span());
        }
        syn::visit::visit_local(self, local);
    }

    fn visit_expr_match(&mut self, expr_match: &'ast syn::ExprMatch) {
        let scrutinee_ty = self.reading.expr(expr_match.expr.span());
        let has_ok_arm = expr_match
            .arms
            .iter()
            .any(|arm| pat_has_result_variant(&arm.pat, "Ok"));
        let has_err_arm = expr_match
            .arms
            .iter()
            .any(|arm| pat_has_result_variant(&arm.pat, "Err"));

        if is_result(scrutinee_ty) || (scrutinee_ty.is_none() && (has_ok_arm || has_err_arm)) {
            for arm in &expr_match.arms {
                if arm.guard.is_some() || !pat_discards_err(&arm.pat, has_ok_arm) {
                    continue;
                }
                let flow = expr_flow(&arm.body, true, &self.macros);
                if !flow.never_falls_back() {
                    self.hit(SwallowKind::MatchIgnoreErr, arm.pat.span());
                }
                self.found.may_be_more |= flow.is_unknown;
            }
        }
        syn::visit::visit_expr_match(self, expr_match);
    }

    fn visit_expr_if(&mut self, expr_if: &'ast syn::ExprIf) {
        if !if_has_terminal_else(expr_if) && self.cond_has_let_ok_on_result(&expr_if.cond) {
            self.hit(SwallowKind::MatchIgnoreErr, expr_if.if_token.span);
        }
        syn::visit::visit_expr_if(self, expr_if);
    }
}

fn is_result(ty: Option<&Ty>) -> bool {
    ty.is_some_and(|t| t.pointee().name == "Result")
}

fn unwrap_parens(mut expr: &syn::Expr) -> &syn::Expr {
    loop {
        match expr {
            syn::Expr::Paren(p) => expr = &p.expr,
            syn::Expr::Group(g) => expr = &g.expr,
            _ => return expr,
        }
    }
}

fn unraw(ident: &syn::Ident) -> String {
    let text = ident.to_string();
    text.strip_prefix("r#").unwrap_or(&text).to_string()
}

fn is_result_ufcs(func: &syn::Expr, method_name: &str) -> bool {
    let syn::Expr::Path(ep) = unwrap_parens(func) else {
        return false;
    };
    let segs: Vec<String> = ep
        .path
        .segments
        .iter()
        .map(|s| s.ident.to_string())
        .collect();
    if let Some(qself) = &ep.qself {
        let is_res_ty = Ty::of(&qself.ty).pointee().name == "Result";
        return is_res_ty && segs.last().is_some_and(|m| m == method_name);
    }
    let refs: Vec<&str> = segs.iter().map(String::as_str).collect();
    matches!(refs.as_slice(), [.., "Result", m] if *m == method_name)
}

fn is_result_variant_path(path: &syn::Path, variant: &str) -> bool {
    let segs: Vec<String> = path.segments.iter().map(|s| s.ident.to_string()).collect();
    let refs: Vec<&str> = segs.iter().map(String::as_str).collect();
    matches!(refs.as_slice(), [v] | [.., "Result", v] if *v == variant)
}

fn inner_pat_span(mut pat: &syn::Pat) -> proc_macro2::Span {
    loop {
        match pat {
            syn::Pat::Type(pt) => pat = &pt.pat,
            syn::Pat::Paren(pp) => pat = &pp.pat,
            other => return other.span(),
        }
    }
}

fn if_has_terminal_else(expr_if: &syn::ExprIf) -> bool {
    match &expr_if.else_branch {
        None => false,
        Some((_, branch)) => match unwrap_parens(branch) {
            syn::Expr::If(next_if) => if_has_terminal_else(next_if),
            _ => true,
        },
    }
}

fn is_discard_pat(pat: &syn::Pat) -> bool {
    match pat {
        syn::Pat::Wild(_) => true,
        syn::Pat::Ident(pi) => unraw(&pi.ident).starts_with('_'),
        syn::Pat::Type(pt) => is_discard_pat(&pt.pat),
        syn::Pat::Paren(pp) => is_discard_pat(&pp.pat),
        _ => false,
    }
}

fn pat_has_result_variant(pat: &syn::Pat, variant: &str) -> bool {
    match pat {
        syn::Pat::TupleStruct(pts) => is_result_variant_path(&pts.path, variant),
        syn::Pat::Struct(ps) => is_result_variant_path(&ps.path, variant),
        syn::Pat::Path(pp) => is_result_variant_path(&pp.path, variant),
        syn::Pat::Or(po) => po
            .cases
            .iter()
            .any(|case| pat_has_result_variant(case, variant)),
        syn::Pat::Paren(pp) => pat_has_result_variant(&pp.pat, variant),
        syn::Pat::Reference(pr) => pat_has_result_variant(&pr.pat, variant),
        syn::Pat::Ident(pi) => pi
            .subpat
            .as_ref()
            .is_some_and(|(_, sub)| pat_has_result_variant(sub, variant)),
        _ => false,
    }
}

fn pat_is_ignored_binding(pat: &syn::Pat) -> bool {
    match pat {
        syn::Pat::Wild(_) | syn::Pat::Rest(_) => true,
        syn::Pat::Ident(pi) => unraw(&pi.ident).starts_with('_'),
        syn::Pat::Paren(pp) => pat_is_ignored_binding(&pp.pat),
        syn::Pat::Reference(pr) => pat_is_ignored_binding(&pr.pat),
        syn::Pat::Tuple(pt) => pt.elems.iter().all(pat_is_ignored_binding),
        syn::Pat::Slice(ps) => ps.elems.iter().all(pat_is_ignored_binding),
        _ => false,
    }
}

fn pat_discards_err(pat: &syn::Pat, has_ok_arm: bool) -> bool {
    match pat {
        syn::Pat::Or(po) => po.cases.iter().any(|c| pat_discards_err(c, has_ok_arm)),
        syn::Pat::Paren(pp) => pat_discards_err(&pp.pat, has_ok_arm),
        syn::Pat::Reference(pr) => pat_discards_err(&pr.pat, has_ok_arm),
        syn::Pat::Wild(_) => has_ok_arm,
        syn::Pat::Ident(pi) => match &pi.subpat {
            Some((_, sub)) => pat_discards_err(sub, has_ok_arm),
            None => has_ok_arm && unraw(&pi.ident).starts_with('_'),
        },
        syn::Pat::TupleStruct(pts) if is_result_variant_path(&pts.path, "Err") => {
            pts.elems.iter().all(pat_is_ignored_binding)
        }
        _ => false,
    }
}

fn is_diverging_call(call: &syn::ExprCall) -> bool {
    let syn::Expr::Path(ep) = unwrap_parens(&call.func) else {
        return false;
    };
    let segs: Vec<String> = ep
        .path
        .segments
        .iter()
        .map(|s| s.ident.to_string())
        .collect();
    let refs: Vec<&str> = segs.iter().map(String::as_str).collect();
    matches!(refs.as_slice(), [.., "process", "exit"])
}

fn is_err_constructor_call(call: &syn::ExprCall) -> bool {
    let syn::Expr::Path(ep) = unwrap_parens(&call.func) else {
        return false;
    };
    is_result_variant_path(&ep.path, "Err")
}

fn expr_is_err_value(expr: &syn::Expr) -> bool {
    match unwrap_parens(expr) {
        syn::Expr::Call(call) => is_err_constructor_call(call),
        syn::Expr::Block(eb) => match eb.block.stmts.last() {
            Some(syn::Stmt::Expr(tail, None)) => expr_is_err_value(tail),
            _ => false,
        },
        _ => false,
    }
}

/// The control-flow paths out of a part of an `Err` arm body.
///
/// The outcomes are tracked separately because one body can have several: in
/// `loop { if done { break; } panic!() }` one path panics and another leaves the loop, and only
/// the enclosing `loop` determines that the second one falls through.
#[derive(Debug, Default)]
struct ArmFlow {
    /// A path reaches the code that follows.
    falls_through: bool,
    /// A path returns a non-`Err` fallback value (e.g. `return 0`).
    returns_non_err: bool,
    /// Labels of the `break`s whose target is not resolved yet (`None`: the innermost loop).
    breaks: Vec<Option<String>>,
    /// A path ends with a macro that may leave the function or continue. It does not count as one
    /// that falls through, so that no arm is reported for it.
    is_unknown: bool,
}

impl ArmFlow {
    fn next() -> Self {
        Self {
            falls_through: true,
            ..Self::default()
        }
    }

    fn diverges() -> Self {
        Self::default()
    }

    fn unknown() -> Self {
        Self {
            is_unknown: true,
            ..Self::default()
        }
    }

    /// The same before another statement, which would be unreachable if the macro did not continue.
    fn before_a_statement(mut self) -> Self {
        self.falls_through |= self.is_unknown;
        self.is_unknown = false;
        self
    }

    /// `self` followed by `next`, which is unreachable unless `self` falls through.
    fn then(mut self, next: impl FnOnce() -> Self) -> Self {
        if !self.falls_through {
            return self;
        }
        self.falls_through = false;
        self.or(next())
    }

    /// Either `self` or `other`.
    fn or(mut self, other: Self) -> Self {
        self.falls_through |= other.falls_through;
        self.returns_non_err |= other.returns_non_err;
        self.is_unknown |= other.is_unknown;
        self.breaks.extend(other.breaks);
        self
    }

    /// Resolves the `break`s that `is_target` accepts: they reach the code after the target.
    fn resolve_breaks(mut self, is_target: impl Fn(Option<&str>) -> bool) -> Self {
        let before = self.breaks.len();
        self.breaks.retain(|label| !is_target(label.as_deref()));
        self.falls_through |= self.breaks.len() < before;
        self
    }

    /// Whether every path diverges or yields `Err(...)`. A `break` still without a target leaves
    /// the arm itself, which counts as diverging.
    fn never_falls_back(&self) -> bool {
        !self.falls_through && !self.returns_non_err
    }
}

fn label_name(label: Option<&syn::Label>) -> Option<String> {
    label.map(|l| l.name.ident.to_string())
}

/// Tells the control flow of the macro calls that are in the text of a body.
struct MacroFlows<'a> {
    code: &'a ExpandedBody,
    module: &'a str,
    symbols: &'a Symbols,
}

impl MacroFlows<'_> {
    /// An arm that returns an error has not discarded it, so a macro that returns an error counts
    /// the same as one that panics.
    fn flow_of(&self, mac: &syn::Macro) -> ArmFlow {
        // The body or the program defines a macro of that name, which may do anything.
        if self.code.has_call(mac) {
            return ArmFlow::unknown();
        }
        match macro_exit(mac) {
            MacroExit::Panics | MacroExit::ReturnsError => ArmFlow::diverges(),
            MacroExit::MayReturnError => ArmFlow::next(),
            MacroExit::Continues => {
                let path = names_of(&mac.path);
                let is_of_std = self.symbols.is_macro_of_std(&path, self.module);
                match is_logging(mac) || is_of_std && is_continuing_in_std(mac) {
                    true => ArmFlow::next(),
                    false => ArmFlow::unknown(),
                }
            }
        }
    }
}

/// The control flow of a loop body, with the `break`s that exit this loop resolved.
fn loop_body_flow(
    body: &syn::Block,
    label: Option<&syn::Label>,
    macros: &MacroFlows<'_>,
) -> ArmFlow {
    let own = label_name(label);
    let mut flow = block_flow(body, false, macros);
    // The end of the body jumps back to the start of the loop, not past it.
    flow.falls_through = false;
    flow.resolve_breaks(|target| target.is_none() || target == own.as_deref())
}

/// `allow_tail_err`: `expr` is in a position whose value is the value of the arm, where a plain
/// `Err(...)` propagates the error.
fn expr_flow(expr: &syn::Expr, allow_tail_err: bool, macros: &MacroFlows<'_>) -> ArmFlow {
    if allow_tail_err && expr_is_err_value(expr) {
        return ArmFlow::diverges();
    }
    match unwrap_parens(expr) {
        syn::Expr::Macro(em) => macros.flow_of(&em.mac),
        syn::Expr::Continue(_) => ArmFlow::diverges(),
        syn::Expr::Break(eb) => ArmFlow {
            breaks: vec![eb.label.as_ref().map(|l| l.ident.to_string())],
            ..ArmFlow::default()
        },
        syn::Expr::Return(er) => ArmFlow {
            returns_non_err: !er.expr.as_deref().is_some_and(expr_is_err_value),
            ..ArmFlow::default()
        },
        syn::Expr::Call(call) if is_diverging_call(call) => ArmFlow::diverges(),
        syn::Expr::Block(eb) => {
            let own = label_name(eb.label.as_ref());
            block_flow(&eb.block, allow_tail_err, macros)
                .resolve_breaks(|target| target.is_some() && target == own.as_deref())
        }
        syn::Expr::If(ei) => {
            let else_flow = ei
                .else_branch
                .as_ref()
                .map_or_else(ArmFlow::next, |(_, eb)| {
                    expr_flow(eb, allow_tail_err, macros)
                });
            block_flow(&ei.then_branch, allow_tail_err, macros).or(else_flow)
        }
        syn::Expr::Match(em) => em
            .arms
            .iter()
            .map(|a| expr_flow(&a.body, allow_tail_err, macros))
            .reduce(ArmFlow::or)
            .unwrap_or_else(ArmFlow::next),
        syn::Expr::Loop(el) => loop_body_flow(&el.body, el.label.as_ref(), macros),
        // These two may run zero times, so the code after them is always reachable.
        syn::Expr::While(ew) => {
            loop_body_flow(&ew.body, ew.label.as_ref(), macros).or(ArmFlow::next())
        }
        syn::Expr::ForLoop(ef) => {
            loop_body_flow(&ef.body, ef.label.as_ref(), macros).or(ArmFlow::next())
        }
        _ => ArmFlow::next(),
    }
}

fn block_flow(block: &syn::Block, allow_tail_err: bool, macros: &MacroFlows<'_>) -> ArmFlow {
    let last = block.stmts.len().saturating_sub(1);
    block
        .stmts
        .iter()
        .enumerate()
        .fold(ArmFlow::next(), |flow, (idx, stmt)| {
            flow.before_a_statement().then(|| match stmt {
                syn::Stmt::Macro(sm) => macros.flow_of(&sm.mac),
                syn::Stmt::Expr(e, semi) => {
                    let is_tail = idx == last && semi.is_none();
                    expr_flow(e, allow_tail_err && is_tail, macros)
                }
                syn::Stmt::Local(local) => local.init.as_ref().map_or_else(ArmFlow::next, |init| {
                    expr_flow(&init.expr, false, macros).then(|| match &init.diverge {
                        Some((_, diverge)) => ArmFlow::next().or(expr_flow(diverge, false, macros)),
                        None => ArmFlow::next(),
                    })
                }),
                syn::Stmt::Item(_) => ArmFlow::next(),
            })
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::ast::Span;
    use crate::domain::effect_check::check_effects;
    use crate::domain::parser::parse_program;

    #[test]
    fn parses_allow_swallow_attributes() {
        let mk = |text: &str, is_inner: bool| Attr {
            text: text.to_string(),
            span: Span::new(1),
            is_inner,
        };
        assert_eq!(
            parse_allow_swallow(&mk(r#"#[allow_swallow = "best-effort cache"]"#, false)),
            Some(ReasonAttr::Valid("best-effort cache".to_string()))
        );
        assert_eq!(
            parse_allow_swallow(&mk(r#"#[allow_swallow = ""]"#, false)),
            Some(ReasonAttr::EmptyReason)
        );
        assert_eq!(
            parse_allow_swallow(&mk(r#"#[allow_swallow = "   "]"#, false)),
            Some(ReasonAttr::EmptyReason)
        );
        assert_eq!(
            parse_allow_swallow(&mk("#[allow_swallow]", false)),
            Some(ReasonAttr::Malformed)
        );
        assert_eq!(
            parse_allow_swallow(&mk("#[allow_swallow = 42]", false)),
            Some(ReasonAttr::Malformed)
        );
        assert_eq!(
            parse_allow_swallow(&mk(r#"#![allow_swallow = "inner"]"#, true)),
            None
        );
        assert_eq!(parse_allow_swallow(&mk("#[must_use]", false)), None);
    }

    #[test]
    fn detects_all_five_swallow_patterns_and_allows_option_and_proper_handling() {
        let src = r#"
fn may_fail() -> Result<i32, String> { Ok(1) }
fn maybe() -> Option<i32> { Some(1) }

#[no_swallow]
mod strict {
    use super::{may_fail, maybe};

    pub fn bad_ok() -> Option<i32> { may_fail().ok() }
    pub fn bad_ufcs_ok() -> Option<i32> { Result::ok(may_fail()) }
    pub fn bad_unwrap_or() -> i32 { may_fail().unwrap_or(0) }
    pub fn bad_unwrap_or_default() -> i32 { may_fail().unwrap_or_default() }
    pub fn bad_parse_unwrap_or(s: &str) -> i32 { s.parse::<i32>().unwrap_or(0) }
    pub fn bad_unwrap_or_else() -> i32 { may_fail().unwrap_or_else(|_| 0) }
    pub fn bad_ext_unwrap_or_else() -> i32 { ext::call().unwrap_or_else(|_| 0) }
    pub fn bad_let_wild() { let _ = may_fail(); }
    pub fn bad_let_underscore() { let _x = may_fail(); }
    pub fn bad_match_ignore() -> i32 {
        match may_fail() {
            Ok(v) => v,
            Err(_) => 0,
        }
    }
    pub fn bad_match_return_fallback() -> i32 {
        match may_fail() {
            Ok(v) => v,
            Err(_) => return 0,
        }
    }
    pub fn bad_if_let_ok() {
        if let Ok(v) = may_fail() {
            let _n = v;
        }
    }

    pub fn ok_option() -> i32 {
        let a = maybe().unwrap_or(0);
        let b = maybe().unwrap_or_default();
        let c = maybe().unwrap_or_else(|| 0);
        a + b + c
    }

    pub fn ok_propagate() -> Result<i32, String> {
        let v = may_fail()?;
        Ok(v)
    }

    pub fn ok_handled_err() -> i32 {
        match may_fail() {
            Ok(v) => v,
            Err(e) => {
                let _ = e.len();
                0
            }
        }
    }

    pub fn ok_diverging_err() -> i32 {
        match may_fail() {
            Ok(v) => v,
            Err(_) => panic!("unexpected"),
        }
    }

    pub fn ok_return_err() -> Result<i32, String> {
        match may_fail() {
            Ok(v) => Ok(v),
            Err(_) => return Err("failed".to_string()),
        }
    }
}
"#;
        let program = parse_program(src).unwrap();
        let diags = check_effects(&program);
        let e0408: Vec<&Diagnostic> = diags.iter().filter(|d| d.code == RsfxCode::E0408).collect();
        assert_eq!(e0408.len(), 12, "diagnostics: {diags:?}");
        for good in [
            "ok_option",
            "ok_propagate",
            "ok_handled_err",
            "ok_diverging_err",
            "ok_return_err",
        ] {
            assert!(
                !e0408.iter().any(|d| d.message.contains(good)),
                "unexpected E0408 for {good}: {e0408:?}"
            );
        }
    }

    #[test]
    fn an_err_arm_that_diverges_by_a_macro_has_not_discarded_the_error() {
        let src = r#"
fn may_fail() -> Result<i32, String> { Ok(1) }

#[no_swallow]
mod strict {
    use super::may_fail;

    pub fn ok_bail() -> Result<i32, String> {
        match may_fail() {
            Ok(v) => Ok(v),
            Err(_) => bail!("failed"),
        }
    }

    pub fn ok_panic() -> i32 {
        match may_fail() {
            Ok(v) => v,
            Err(_) => panic!("failed"),
        }
    }

    pub fn bad_ensure(k: bool) -> i32 {
        match may_fail() {
            Ok(v) => v,
            Err(_) => {
                ensure!(k, "failed");
                0
            }
        }
    }
}
"#;
        let program = parse_program(src).unwrap();
        let diags = check_effects(&program);
        let e0408: Vec<&Diagnostic> = diags.iter().filter(|d| d.code == RsfxCode::E0408).collect();
        assert_eq!(e0408.len(), 1, "diagnostics: {diags:?}");
        assert!(e0408[0].message.contains("bad_ensure"), "{e0408:?}");
    }

    /// A macro of another crate may leave the function if nothing follows it, one of the standard
    /// library or one that logs does not.
    #[test]
    fn an_err_arm_with_a_macro_that_is_not_known_is_not_reported() {
        let src = r#"
fn may_fail() -> Result<i32, String> { Ok(1) }

#[no_swallow]
mod strict {
    use super::may_fail;
    use other::concat;

    pub fn ok_alone() -> i32 {
        match may_fail() { Ok(v) => v, Err(_) => give_up!("failed") }
    }
    pub fn ok_at_the_end() {
        match may_fail() { Ok(_) => {} Err(_) => { println!("failed"); other::give_up!("failed"); } }
    }
    pub fn ok_before_an_error() -> Result<i32, String> {
        match may_fail() { Ok(v) => Ok(v), Err(_) => { note!("failed"); Err(String::new()) } }
    }
    pub fn ok_other_warn() {
        match may_fail() { Ok(_) => {} Err(_) => other::warn!("failed") }
    }
    pub fn ok_imported() -> &'static str {
        match may_fail() { Ok(_) => "saved", Err(_) => concat!("not", "saved") }
    }
    #[allow_swallow = "the macro only logs the error"]
    pub fn ok_allowed() -> i32 {
        match may_fail() { Ok(v) => v, Err(_) => { other::warn!("failed"); 0 } }
    }

    pub fn bad_print() {
        match may_fail() { Ok(_) => {} Err(_) => println!("failed") }
    }
    pub fn bad_print_by_path() {
        match may_fail() { Ok(_) => {} Err(_) => { std::eprintln!("failed"); } }
    }
    pub fn bad_before_a_value() -> i32 {
        match may_fail() { Ok(v) => v, Err(_) => { note!("failed"); 0 } }
    }
    pub fn bad_log() {
        match may_fail() { Ok(_) => {} Err(_) => warn!("failed") }
    }
    pub fn bad_log_by_path() {
        match may_fail() { Ok(_) => {} Err(_) => { tracing::error!("failed"); } }
    }
    pub fn bad_line() -> u32 {
        match may_fail() { Ok(_) => 0, Err(_) => line!() }
    }
    pub fn bad_other_path(k: bool) -> i32 {
        match may_fail() { Ok(v) => v, Err(_) => if k { give_up!("failed") } else { 0 } }
    }
}
"#;
        let program = parse_program(src).unwrap();
        let diags = check_effects(&program);
        let hits: Vec<&Diagnostic> = diags.iter().filter(|d| d.code == RsfxCode::E0408).collect();
        assert_eq!(hits.len(), 7, "{diags:?}");
        for name in [
            "`bad_before_a_value`",
            "`bad_log`",
            "`bad_log_by_path`",
            "`bad_print`",
            "`bad_print_by_path`",
            "`bad_line`",
            "`bad_other_path`",
        ] {
            assert!(
                hits.iter().any(|d| d.message.contains(name)),
                "{name}: {diags:?}"
            );
        }
        assert!(diags.iter().all(|d| d.code != RsfxCode::W0403), "{diags:?}");
    }

    #[test]
    fn no_double_report_on_let_discard_of_ok_method() {
        let src = r#"
fn may_fail() -> Result<i32, String> { Ok(1) }

#[no_swallow]
fn f() {
    let _ = may_fail().ok();
}
"#;
        let program = parse_program(src).unwrap();
        let diags = check_effects(&program);
        assert_eq!(diags.len(), 1, "{diags:?}");
        assert_eq!(diags[0].code, RsfxCode::E0408);
        assert!(diags[0].message.contains(".ok()"), "{diags:?}");
    }

    /// On the default stack of a thread, with the form of code that overflows it first. The code of
    /// the macro is checked only if the whole is not nested too deeply.
    #[test]
    fn a_macro_that_is_nested_deeply_does_not_overflow_the_stack() {
        for (levels, around, expected) in [(10, 0, 2), (18, 0, 2), (18, 30, 1), (60, 30, 1)] {
            let step = "Some(deep!($($t)*)).unwrap_or(0)";
            let found = errors_of_deep(step, levels, around);
            assert_eq!(found, expected, "{levels} levels in {around} parentheses");
        }
    }

    /// The same for code that is deep without a bracket: `a + 1 + 1` is a sum in a sum.
    #[test]
    fn a_macro_with_a_long_chain_does_not_overflow_the_stack() {
        for link in [".max(1)", " + 1"] {
            for (levels, links, expected) in [(2, 10, 2), (5, 10, 2), (6, 10, 1), (35, 10, 1)] {
                let step = format!("deep!($($t)*){}", link.repeat(links));
                let found = errors_of_deep(&step, levels, 0);
                assert_eq!(found, expected, "{levels} levels of {links} times `{link}`");
            }
        }
    }

    /// The number of errors in a function that discards one error itself, and another one in the code
    /// of a macro that calls itself `levels` times, each time in the code `step`.
    fn errors_of_deep(step: &str, levels: usize, around: usize) -> usize {
        let src = format!(
            "fn may_fail() -> Result<u32, String> {{ Ok(1) }}\n\
             macro_rules! deep {{\n\
                 () => {{ may_fail().unwrap_or(0) }};\n\
                 (a $($t:tt)*) => {{ {step} }};\n\
             }}\n\
             #[no_swallow]\n\
             fn f() -> u32 {{\n\
                 let _ = may_fail();\n\
                 {}deep!({}){}\n\
             }}\n",
            "(".repeat(around),
            "a ".repeat(levels),
            ")".repeat(around)
        );
        let check = move || {
            let program = parse_program(&src).unwrap();
            let found = check_effects(&program).into_iter();
            found.filter(|one| one.code == RsfxCode::E0408).count()
        };
        let thread = std::thread::Builder::new().stack_size(2 << 20);
        thread.spawn(check).unwrap().join().unwrap()
    }
}
