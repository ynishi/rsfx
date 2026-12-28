//! `#[no_swallow]`: static rejection of silent error-discarding patterns on `Result` (`E0408`),
//! paired with reason-bearing opt-out `#[allow_swallow = "<non-empty reason>"]` (`E0409` /
//! `W0403`).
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
//! ## Diagnostics
//!
//! - `E0408`: a function or method in a `#[no_swallow]` scope silently discards a `Result` error
//!   via `.ok()`, `.unwrap_or_else(...)`, `.unwrap_or(...)` / `.unwrap_or_default()`,
//!   `let _ = <Result>` / `let _x = <Result>`, `match` with an unpropagated ignored `Err` arm,
//!   or `if let Ok(..) = <Result>` without `else`.
//!   Fix by propagating with `?`, handling the bound error in `Err(e) => ...`, or adding an
//!   explicit `#[allow_swallow = "<non-empty reason>"]` when discarding is justified.
//! - `E0409`: `#[allow_swallow]` has an empty/whitespace reason or malformed syntax.
//!   Fix by writing `#[allow_swallow = "<non-empty reason>"]`.
//! - `W0403`: `#[allow_swallow = "..."]` is unnecessary (outside any `#[no_swallow]` scope,
//!   duplicated on the same function, or placed on a body with no error-swallowing pattern).
//!   Fix by removing the redundant attribute.

use std::collections::BTreeSet;

use proc_macro2::{Span as ProcSpan, TokenStream};
use syn::spanned::Spanned;
use syn::visit::Visit;

use crate::domain::ast::{Attr, Diagnostic, FnDecl, Item, Program};
use crate::domain::body::parse_body;
use crate::domain::contract_check::{ReasonAttr, parse_reason_attr};
use crate::domain::no_alloc::{ProgramReturns, uses_and_names};
use crate::domain::symbols::{Imports, Placed, Symbols, Ty, params_of, submodule};
use crate::domain::types::{self, Place, Reading, Returns};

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
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SwallowHit {
    pub kind: SwallowKind,
    pub line: usize,
}

/// Parse an outer `#[allow_swallow ...]` attribute.
///
/// Returns `None` for inner attributes, non-`allow_swallow` attributes, or syntactically invalid
/// attributes (which remain in the lowered Rust so `rustc` rejects them).
pub fn parse_allow_swallow(attr: &Attr) -> Option<ReasonAttr> {
    parse_reason_attr(attr, "allow_swallow")
}

/// Enforce `#[no_swallow]` (`E0408`) and validate `#[allow_swallow]` (`E0409`, `W0403`) across
/// the program.
pub fn check_no_swallow(program: &Program, symbols: &Symbols, diagnostics: &mut Vec<Diagnostic>) {
    let mut modules = BTreeSet::new();
    marked_modules(program, "", false, &mut modules);
    if modules.is_empty() && !has_relevant_attr(program) {
        return;
    }
    let (code, _) = symbols.code_of(program);
    let returns = ProgramReturns::new(code, symbols);
    for placed in returns.iter_placed() {
        if placed.is_contract {
            continue;
        }
        let in_scope = modules.contains(&placed.module) || is_marked(&placed.func);
        check_fn(placed, in_scope, symbols, &returns, diagnostics);
    }
}

/// Scan a single function or method body for silent `Result` error-swallowing patterns.
pub fn scan_swallows(
    placed: &Placed<'_>,
    symbols: &Symbols,
    returns: &dyn Returns,
) -> Vec<SwallowHit> {
    let func = &*placed.func;
    let Ok(body) = parse_body(&func.body, func.body_span.line) else {
        return Vec::new();
    };
    let mut uses = Imports::default();
    let mut names = BTreeSet::new();
    if let Ok(tokens) = func.body.parse::<TokenStream>() {
        uses_and_names(tokens, &mut uses, &mut names);
    }
    let params = params_of(func);
    let mut bounds = placed.bounds.clone();
    bounds.extend(params.bounds);
    let place = Place {
        func,
        module: &placed.module,
        owner: placed.owner.as_deref(),
        uses: &uses,
        bounds: &bounds,
    };
    let reading = types::read(place, symbols, returns);
    let mut scanner = SwallowScanner {
        first_line: func.body_span.line,
        reading,
        hits: Vec::new(),
    };
    scanner.visit_block(&body.block);
    scanner.hits
}

fn check_fn(
    placed: &Placed<'_>,
    in_scope: bool,
    symbols: &Symbols,
    returns: &dyn Returns,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let func = &*placed.func;
    let file = symbols.file_of(&placed.module);

    let mut first_valid_allow: Option<usize> = None;
    for attr in &func.attrs {
        match parse_allow_swallow(attr) {
            None => {}
            Some(ReasonAttr::EmptyReason) => {
                diagnostics.push(
                    Diagnostic::new(
                        "E0409",
                        format!(
                            "`#[allow_swallow]` on function `{}` requires a non-empty reason string, e.g. `#[allow_swallow = \"reason\"]`",
                            func.name
                        ),
                        attr.span.line,
                    )
                    .in_file(file),
                );
            }
            Some(ReasonAttr::Malformed) => {
                diagnostics.push(
                    Diagnostic::new(
                        "E0409",
                        format!(
                            "malformed `#[allow_swallow]` on function `{}`; write `#[allow_swallow = \"<reason>\"]`",
                            func.name
                        ),
                        attr.span.line,
                    )
                    .in_file(file),
                );
            }
            Some(ReasonAttr::Valid(_)) => {
                if first_valid_allow.is_some() {
                    diagnostics.push(
                        Diagnostic::warning(
                            "W0403",
                            format!("duplicate `#[allow_swallow]` on function `{}`", func.name),
                            attr.span.line,
                        )
                        .in_file(file),
                    );
                } else {
                    first_valid_allow = Some(attr.span.line);
                    if !in_scope {
                        diagnostics.push(
                            Diagnostic::warning(
                                "W0403",
                                format!(
                                    "unnecessary `#[allow_swallow]` on function `{}`: not in a `#[no_swallow]` scope",
                                    func.name
                                ),
                                attr.span.line,
                            )
                            .in_file(file),
                        );
                    }
                }
            }
        }
    }

    if !in_scope {
        return;
    }

    let hits = scan_swallows(placed, symbols, returns);
    if let Some(allow_line) = first_valid_allow {
        if hits.is_empty() {
            diagnostics.push(
                Diagnostic::warning(
                    "W0403",
                    format!(
                        "unnecessary `#[allow_swallow]` on function `{}`: body contains no error-swallowing pattern",
                        func.name
                    ),
                    allow_line,
                )
                .in_file(file),
            );
        }
        return;
    }

    for hit in hits {
        diagnostics.push(
            Diagnostic::new(
                "E0408",
                format!(
                    "function `{}` is in a `#[no_swallow]` scope and {}",
                    func.name,
                    hit.kind.description()
                ),
                hit.line,
            )
            .in_file(file),
        );
    }
}

fn is_marked(func: &FnDecl) -> bool {
    func.attrs.iter().any(Attr::is_no_swallow)
}

fn has_fn_relevant_attr(func: &FnDecl) -> bool {
    func.attrs
        .iter()
        .any(|attr| attr.is_no_swallow() || parse_allow_swallow(attr).is_some())
}

fn has_relevant_attr(program: &Program) -> bool {
    program.items.iter().any(|item| match item {
        Item::Function(func) => has_fn_relevant_attr(func),
        Item::ImplBlock(block) => block.methods.iter().any(has_fn_relevant_attr),
        Item::ModInline { program, .. } => has_relevant_attr(program),
        _ => false,
    })
}

fn marked_modules(program: &Program, module: &str, marked: bool, out: &mut BTreeSet<String>) {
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
                marked || contract.no_swallow,
                out,
            );
        }
    }
}

struct SwallowScanner {
    first_line: usize,
    reading: Reading,
    hits: Vec<SwallowHit>,
}

impl SwallowScanner {
    fn line(&self, span: ProcSpan) -> usize {
        self.first_line + span.start().line.saturating_sub(1)
    }

    fn receiver_ty(&self, call: &syn::ExprMethodCall) -> Option<&Ty> {
        self.reading
            .receivers
            .get(&call.method.span().byte_range().start)
            .or_else(|| self.reading.expr(call.receiver.span()))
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

impl<'ast> Visit<'ast> for SwallowScanner {
    fn visit_expr_method_call(&mut self, call: &'ast syn::ExprMethodCall) {
        let name = call.method.to_string();
        let recv_ty = self.receiver_ty(call);
        match name.as_str() {
            "ok" if call.args.is_empty() && (recv_ty.is_none() || is_result(recv_ty)) => {
                self.hits.push(SwallowHit {
                    kind: SwallowKind::OkMethod,
                    line: self.line(call.method.span()),
                });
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
                    self.hits.push(SwallowHit {
                        kind: SwallowKind::UnwrapOrElse,
                        line: self.line(call.method.span()),
                    });
                }
            }
            "unwrap_or" if call.args.len() == 1 && is_result(recv_ty) => {
                self.hits.push(SwallowHit {
                    kind: SwallowKind::UnwrapOr,
                    line: self.line(call.method.span()),
                });
            }
            "unwrap_or_default" if call.args.is_empty() && is_result(recv_ty) => {
                self.hits.push(SwallowHit {
                    kind: SwallowKind::UnwrapOr,
                    line: self.line(call.method.span()),
                });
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
            self.hits.push(SwallowHit {
                kind,
                line: self.line(call.func.span()),
            });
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
            self.hits.push(SwallowHit {
                kind: SwallowKind::LetDiscard,
                line: self.line(local.pat.span()),
            });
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
                if arm.guard.is_none()
                    && pat_discards_err(&arm.pat, has_ok_arm)
                    && !expr_flow(&arm.body, true).never_falls_back()
                {
                    self.hits.push(SwallowHit {
                        kind: SwallowKind::MatchIgnoreErr,
                        line: self.line(arm.pat.span()),
                    });
                }
            }
        }
        syn::visit::visit_expr_match(self, expr_match);
    }

    fn visit_expr_if(&mut self, expr_if: &'ast syn::ExprIf) {
        if !if_has_terminal_else(expr_if) && self.cond_has_let_ok_on_result(&expr_if.cond) {
            self.hits.push(SwallowHit {
                kind: SwallowKind::MatchIgnoreErr,
                line: self.line(expr_if.if_token.span),
            });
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

fn is_diverging_macro(mac: &syn::Macro) -> bool {
    mac.path.segments.last().is_some_and(|seg| {
        matches!(
            seg.ident.to_string().as_str(),
            "panic" | "unreachable" | "todo" | "unimplemented" | "bail"
        )
    })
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

/// Where control can go from a piece of an `Err` arm body.
///
/// The outcomes are kept apart because one body can have several: in
/// `loop { if done { break; } panic!() }` one path panics and another leaves the loop, and only
/// the enclosing `loop` can tell that the second one falls through.
#[derive(Debug, Default)]
struct ArmFlow {
    /// A path reaches the code that follows.
    falls_through: bool,
    /// A path returns a non-`Err` fallback value (e.g. `return 0`).
    returns_non_err: bool,
    /// Labels of the `break`s whose target is not found yet (`None`: the innermost loop).
    breaks: Vec<Option<String>>,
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
        self.breaks.extend(other.breaks);
        self
    }

    /// Resolves the `break`s that `is_target` accepts: they reach the code after the target.
    fn land_breaks(mut self, is_target: impl Fn(Option<&str>) -> bool) -> Self {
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

fn macro_flow(mac: &syn::Macro) -> ArmFlow {
    if is_diverging_macro(mac) {
        ArmFlow::diverges()
    } else {
        ArmFlow::next()
    }
}

/// The flow of a loop body, with the `break`s that leave this loop resolved.
fn loop_body_flow(body: &syn::Block, label: Option<&syn::Label>) -> ArmFlow {
    let own = label_name(label);
    let mut flow = block_flow(body, false);
    // The end of the body goes back to the start of the loop, not past it.
    flow.falls_through = false;
    flow.land_breaks(|target| target.is_none() || target == own.as_deref())
}

/// `allow_tail_err`: `expr` is in a position whose value is the value of the arm, where a plain
/// `Err(...)` propagates the error.
fn expr_flow(expr: &syn::Expr, allow_tail_err: bool) -> ArmFlow {
    if allow_tail_err && expr_is_err_value(expr) {
        return ArmFlow::diverges();
    }
    match unwrap_parens(expr) {
        syn::Expr::Macro(em) => macro_flow(&em.mac),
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
            block_flow(&eb.block, allow_tail_err)
                .land_breaks(|target| target.is_some() && target == own.as_deref())
        }
        syn::Expr::If(ei) => {
            let else_flow = ei
                .else_branch
                .as_ref()
                .map_or_else(ArmFlow::next, |(_, eb)| expr_flow(eb, allow_tail_err));
            block_flow(&ei.then_branch, allow_tail_err).or(else_flow)
        }
        syn::Expr::Match(em) => em
            .arms
            .iter()
            .map(|a| expr_flow(&a.body, allow_tail_err))
            .reduce(ArmFlow::or)
            .unwrap_or_else(ArmFlow::next),
        syn::Expr::Loop(el) => loop_body_flow(&el.body, el.label.as_ref()),
        // These two may run zero times, so the code after them is always reachable.
        syn::Expr::While(ew) => loop_body_flow(&ew.body, ew.label.as_ref()).or(ArmFlow::next()),
        syn::Expr::ForLoop(ef) => loop_body_flow(&ef.body, ef.label.as_ref()).or(ArmFlow::next()),
        _ => ArmFlow::next(),
    }
}

fn block_flow(block: &syn::Block, allow_tail_err: bool) -> ArmFlow {
    let last = block.stmts.len().saturating_sub(1);
    block
        .stmts
        .iter()
        .enumerate()
        .fold(ArmFlow::next(), |flow, (idx, stmt)| {
            flow.then(|| match stmt {
                syn::Stmt::Macro(sm) => macro_flow(&sm.mac),
                syn::Stmt::Expr(e, semi) => {
                    expr_flow(e, allow_tail_err && idx == last && semi.is_none())
                }
                syn::Stmt::Local(local) => local.init.as_ref().map_or_else(ArmFlow::next, |init| {
                    expr_flow(&init.expr, false).then(|| match &init.diverge {
                        Some((_, diverge)) => ArmFlow::next().or(expr_flow(diverge, false)),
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
        let e0408: Vec<&Diagnostic> = diags.iter().filter(|d| d.code == "E0408").collect();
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
        assert_eq!(diags[0].code, "E0408");
        assert!(diags[0].message.contains(".ok()"), "{diags:?}");
    }
}
