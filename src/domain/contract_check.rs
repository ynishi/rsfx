//! Contract substance classification, `#[no_contract]` attribute parsing, and body assertion
//! detection.
//!
//! This module is the single decision owner for:
//! - [`classify_contract`]: whether a `requires` / `ensures` / `covers` clause is substantive or
//!   vacuous (used for [`W0401`](crate::domain::code::RsfxCode::W0401),
//!   [`E0403`](crate::domain::code::RsfxCode::E0403), and PBT `PASS` / `SMOKE` classification).
//! - [`verdict_of`]: whether what a `#[property]` gives says if it holds.
//! - [`parse_reason_attr`] / [`parse_no_contract`]: parsing reason-bearing outer attributes
//!   (`#[no_contract = "<non-empty reason>"]`, `#[allow_swallow = "<non-empty reason>"]`).
//! - [`body_has_assertion`]: whether a `#[property]` function body contains a non-trivial
//!   `assert!` / `assert_eq!` / `assert_ne!` invocation.
//!
//! Note on [`body_has_assertion`]: assertions delegated to a separate helper function are not
//! detected by syntactic body traversal; write the assertion directly in the `#[property]` body
//! or return `bool` / `Option<bool>`.
//!
//! # `covers`
//!
//! `covers <expr>` stands where `requires` and `ensures` stand, in any order, with commas between
//! several expressions or as several clauses. It is an order to `rsfx test`, and no promise: at
//! least one case that passes has to meet it. So it does not satisfy `#[require_contracts]`, Verus
//! is not given it, and it is in no Rust that `emit-rust`, `build` or `run` make. `rsfx check`
//! looks at its types.
//!
//! It speaks of the arguments and of `result`, as an `ensures` does. In both, an `old(..)` is what is
//! in it before the call ([`old`](crate::domain::old)), so it speaks of what that speaks of.
//!
//! `requires`, `ensures` and `with` are kept for the clauses of a head. `covers` may still be a
//! name of the program: it starts a clause only where what is before it can be read as it stands,
//! and where no expression goes on behind it.
//!
//! ```text
//! ensures n > 0 covers n > 9      a clause: `n > 0` is whole
//! ensures n > 0,
//! covers (n > 9)                  a clause: a blank stands before the `(`
//! ensures n == covers(n)          a name: `n ==` is not whole
//! ensures n > 0, covers(n)        a name: the `(` stands right behind it
//! ensures n > 0, covers - 1 < n   a name: the `-` has a blank behind it
//! ensures n > 0, covers -1 < n    a clause, `-1 < n`
//! requires n > 0, covers {        a name: nothing is left for a clause
//! ```
//!
//! A function that only a `covers` calls is unused in what `build` makes, and `rustc` says so: put
//! `#[allow(dead_code)]` on it.

use std::collections::BTreeSet;

use proc_macro2::{TokenStream, TokenTree};
use syn::parse::Parser;
use syn::visit::Visit;

use crate::domain::ast::{Attr, Contract, ContractKind, FnDecl};
use crate::domain::body::parse_body;

/// Why a contract clause is considered vacuous.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VacuousReason {
    /// The clause is a boolean `true` literal (e.g. `true`, `(true)`).
    AlwaysTrue,
    /// The clause is a boolean `false` literal: a `requires` makes the contract vacuously
    /// satisfied, and a `covers` is met by no case.
    AlwaysFalse,
    /// The clause references no relevant binding (parameters / `self` / const generics for
    /// `requires`; additionally `result` for `ensures` and `covers`).
    Unbound,
    /// A `covers` references the `result` of a `#[property]` alone, which is its verdict: `true`
    /// in each case that passes, and no other case is counted.
    PassingVerdict,
}

/// How a `#[property]` function's return value is interpreted as a pass/fail verdict.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Verdict {
    Bool,
    OptionBool,
}

/// `None`: what the function gives is no verdict. `is_asked`: it is a `#[property]`.
pub fn verdict_of(func: &FnDecl, is_asked: bool) -> Option<Verdict> {
    if !is_asked {
        return None;
    }
    let returns: String = func.return_type.as_ref()?.split_whitespace().collect();
    match returns.as_str() {
        "bool" => Some(Verdict::Bool),
        "Option<bool>" => Some(Verdict::OptionBool),
        _ => None,
    }
}

/// Whether a contract clause asserts something substantive or is vacuous.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ContractSubstance {
    Substantive,
    Vacuous(VacuousReason),
}

/// Parsed form of a reason-bearing outer attribute (`#[<name> = "<non-empty reason>"]`),
/// such as `#[no_contract = "..."]` or `#[allow_swallow = "..."]`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReasonAttr {
    /// `#[<name> = "<non-empty reason>"]`.
    Valid(String),
    /// `#[<name> = ""]` or whitespace-only string.
    EmptyReason,
    /// `#[<name>]`, `#[<name>(...)]`, or non-string value.
    Malformed,
}

/// Parsed form of a `#[no_contract ...]` outer attribute.
pub type NoContractAttr = ReasonAttr;

/// Classify whether `contract` on `func` is substantive or vacuous.
///
/// Unparseable expressions are treated as [`ContractSubstance::Substantive`] so that
/// [`E0001`](crate::domain::code::RsfxCode::E0001) /
/// `rustc` reports the syntax error without emitting a duplicate vacuous-contract warning.
/// `ensures false` is likewise [`ContractSubstance::Substantive`] because it is an always-failing
/// assertion rather than a no-op.
pub fn classify_contract(func: &FnDecl, contract: &Contract) -> ContractSubstance {
    let Ok(expr) = syn::parse_str::<syn::Expr>(&contract.expr) else {
        return ContractSubstance::Substantive;
    };

    if let syn::Expr::Lit(syn::ExprLit {
        lit: syn::Lit::Bool(lit_bool),
        ..
    }) = unwrap_parens(&expr)
    {
        if lit_bool.value {
            return ContractSubstance::Vacuous(VacuousReason::AlwaysTrue);
        }
        return match contract.kind {
            ContractKind::Requires | ContractKind::Covers => {
                ContractSubstance::Vacuous(VacuousReason::AlwaysFalse)
            }
            ContractKind::Ensures => ContractSubstance::Substantive,
        };
    }

    let Some(mut bindings) = collect_fn_bindings(func) else {
        return ContractSubstance::Substantive;
    };
    let is_property = func.attrs.iter().any(Attr::is_property);
    let covers_verdict =
        contract.kind == ContractKind::Covers && verdict_of(func, is_property).is_some();
    let speaks_of_result = match contract.kind {
        ContractKind::Requires => false,
        ContractKind::Ensures => true,
        ContractKind::Covers => !covers_verdict,
    };
    if speaks_of_result {
        bindings.insert("result".to_string());
    }

    if expr_references_any(&expr, &bindings) {
        return ContractSubstance::Substantive;
    }
    let result = BTreeSet::from(["result".to_string()]);
    if covers_verdict && expr_references_any(&expr, &result) {
        ContractSubstance::Vacuous(VacuousReason::PassingVerdict)
    } else {
        ContractSubstance::Vacuous(VacuousReason::Unbound)
    }
}

/// Parse an outer reason-bearing attribute `#[<attr_name> = "<non-empty reason>"]`.
///
/// Returns `None` for inner attributes, attributes with a different name, or syntactically
/// invalid attributes (which remain in the lowered Rust so `rustc` rejects them).
pub fn parse_reason_attr(attr: &Attr, attr_name: &str) -> Option<ReasonAttr> {
    if attr.is_inner {
        return None;
    }
    let parsed = syn::Attribute::parse_outer.parse_str(&attr.text).ok()?;
    let [single] = parsed.as_slice() else {
        return None;
    };
    if !single.meta.path().is_ident(attr_name) {
        return None;
    }
    match &single.meta {
        syn::Meta::NameValue(nv) => match unwrap_parens(&nv.value) {
            syn::Expr::Lit(syn::ExprLit {
                lit: syn::Lit::Str(lit_str),
                ..
            }) => {
                let reason = lit_str.value();
                if reason.trim().is_empty() {
                    Some(ReasonAttr::EmptyReason)
                } else {
                    Some(ReasonAttr::Valid(reason))
                }
            }
            _ => Some(ReasonAttr::Malformed),
        },
        syn::Meta::Path(_) | syn::Meta::List(_) => Some(ReasonAttr::Malformed),
    }
}

/// The name of the attribute that opts a function out of `#[require_contracts]`.
pub const NO_CONTRACT_ATTR: &str = "no_contract";

/// Parse an outer `#[no_contract ...]` attribute.
///
/// Returns `None` for inner attributes, non-`no_contract` attributes, or syntactically invalid
/// attributes (which remain in the lowered Rust so `rustc` rejects them).
pub fn parse_no_contract(attr: &Attr) -> Option<NoContractAttr> {
    parse_reason_attr(attr, NO_CONTRACT_ATTR)
}

/// Return `true` if `func.body` contains at least one non-trivial `assert!`, `assert_eq!`, or
/// `assert_ne!` macro call (`assert!(true)` and `debug_assert*!` are excluded).
pub fn body_has_assertion(func: &FnDecl) -> bool {
    let Ok(parsed) = parse_body(&func.body, func.body_span.line) else {
        return false;
    };
    let mut finder = AssertionFinder { found: false };
    finder.visit_block(&parsed.block);
    finder.found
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

fn collect_fn_bindings(func: &FnDecl) -> Option<BTreeSet<String>> {
    let head = syn::parse_str::<syn::ItemFn>(&format!("fn f{}{} {{}}", func.generics, func.params))
        .ok()?;
    let mut bindings = BTreeSet::new();
    for input in &head.sig.inputs {
        match input {
            syn::FnArg::Receiver(_) => {
                bindings.insert("self".to_string());
            }
            syn::FnArg::Typed(pat_ty) => {
                collect_pat_bindings(&pat_ty.pat, &mut bindings);
            }
        }
    }
    for param in &head.sig.generics.params {
        if let syn::GenericParam::Const(const_param) = param {
            bindings.insert(unraw(&const_param.ident));
        }
    }
    Some(bindings)
}

fn collect_pat_bindings(pat: &syn::Pat, out: &mut BTreeSet<String>) {
    match pat {
        syn::Pat::Ident(pi) => {
            out.insert(unraw(&pi.ident));
            if let Some((_, sub)) = &pi.subpat {
                collect_pat_bindings(sub, out);
            }
        }
        syn::Pat::Or(po) => {
            for case in &po.cases {
                collect_pat_bindings(case, out);
            }
        }
        syn::Pat::Paren(pp) => collect_pat_bindings(&pp.pat, out),
        syn::Pat::Reference(pr) => collect_pat_bindings(&pr.pat, out),
        syn::Pat::Slice(ps) => {
            for elem in &ps.elems {
                collect_pat_bindings(elem, out);
            }
        }
        syn::Pat::Struct(ps) => {
            for field in &ps.fields {
                collect_pat_bindings(&field.pat, out);
            }
        }
        syn::Pat::Tuple(pt) => {
            for elem in &pt.elems {
                collect_pat_bindings(elem, out);
            }
        }
        syn::Pat::TupleStruct(pts) => {
            for elem in &pts.elems {
                collect_pat_bindings(elem, out);
            }
        }
        syn::Pat::Type(pt) => collect_pat_bindings(&pt.pat, out),
        _ => {}
    }
}

fn remove_pat_bindings(pat: &syn::Pat, bindings: &mut BTreeSet<String>) {
    let mut bound = BTreeSet::new();
    collect_pat_bindings(pat, &mut bound);
    for name in bound {
        bindings.remove(&name);
    }
}

fn cond_references_any(expr: &syn::Expr, bindings: &BTreeSet<String>) -> (bool, BTreeSet<String>) {
    match unwrap_parens(expr) {
        syn::Expr::Let(el) => {
            let referenced = expr_references_any(&el.expr, bindings);
            let mut next = bindings.clone();
            remove_pat_bindings(&el.pat, &mut next);
            (referenced, next)
        }
        syn::Expr::Binary(eb) if matches!(eb.op, syn::BinOp::And(_)) => {
            let (left_ref, after_left) = cond_references_any(&eb.left, bindings);
            let (right_ref, after_right) = cond_references_any(&eb.right, &after_left);
            (left_ref || right_ref, after_right)
        }
        other => (expr_references_any(other, bindings), bindings.clone()),
    }
}

fn block_references_any(block: &syn::Block, bindings: &BTreeSet<String>) -> bool {
    let mut scoped = bindings.clone();
    for stmt in &block.stmts {
        match stmt {
            syn::Stmt::Local(local) => {
                if let Some(init) = &local.init {
                    if expr_references_any(&init.expr, &scoped) {
                        return true;
                    }
                    if let Some((_, diverge)) = &init.diverge
                        && expr_references_any(diverge, &scoped)
                    {
                        return true;
                    }
                }
                remove_pat_bindings(&local.pat, &mut scoped);
            }
            syn::Stmt::Expr(expr, _) => {
                if expr_references_any(expr, &scoped) {
                    return true;
                }
            }
            syn::Stmt::Macro(mac) => {
                if tokens_reference_any(mac.mac.tokens.clone(), &scoped) {
                    return true;
                }
            }
            syn::Stmt::Item(_) => {}
        }
    }
    false
}

fn type_references_any(ty: &syn::Type, bindings: &BTreeSet<String>) -> bool {
    match ty {
        syn::Type::Path(tp) => {
            if tp.qself.is_none()
                && tp.path.leading_colon.is_none()
                && tp.path.segments.len() == 1
                && bindings.contains(&unraw(&tp.path.segments[0].ident))
            {
                return true;
            }
            tp.qself
                .as_ref()
                .is_some_and(|q| type_references_any(&q.ty, bindings))
                || path_args_reference_any(&tp.path, bindings)
        }
        syn::Type::Array(ta) => {
            type_references_any(&ta.elem, bindings) || expr_references_any(&ta.len, bindings)
        }
        syn::Type::Slice(ts) => type_references_any(&ts.elem, bindings),
        syn::Type::Reference(tr) => type_references_any(&tr.elem, bindings),
        syn::Type::Ptr(tp) => type_references_any(&tp.elem, bindings),
        syn::Type::Tuple(tt) => tt.elems.iter().any(|e| type_references_any(e, bindings)),
        syn::Type::Paren(tp) => type_references_any(&tp.elem, bindings),
        syn::Type::Group(tg) => type_references_any(&tg.elem, bindings),
        _ => false,
    }
}

fn path_args_reference_any(path: &syn::Path, bindings: &BTreeSet<String>) -> bool {
    for seg in &path.segments {
        if let syn::PathArguments::AngleBracketed(ab) = &seg.arguments {
            for arg in &ab.args {
                match arg {
                    syn::GenericArgument::Const(expr) if expr_references_any(expr, bindings) => {
                        return true;
                    }
                    syn::GenericArgument::Type(ty) if type_references_any(ty, bindings) => {
                        return true;
                    }
                    _ => {}
                }
            }
        }
    }
    false
}

fn expr_references_any(expr: &syn::Expr, bindings: &BTreeSet<String>) -> bool {
    if bindings.is_empty() {
        return false;
    }
    match expr {
        syn::Expr::Path(ep) => {
            if ep.qself.is_none()
                && ep.path.leading_colon.is_none()
                && ep.path.segments.len() == 1
                && bindings.contains(&unraw(&ep.path.segments[0].ident))
            {
                return true;
            }
            path_args_reference_any(&ep.path, bindings)
        }
        syn::Expr::Field(ef) => expr_references_any(&ef.base, bindings),
        syn::Expr::MethodCall(mc) => {
            expr_references_any(&mc.receiver, bindings)
                || mc.args.iter().any(|arg| expr_references_any(arg, bindings))
        }
        syn::Expr::Call(c) => {
            expr_references_any(&c.func, bindings)
                || c.args.iter().any(|arg| expr_references_any(arg, bindings))
        }
        syn::Expr::Block(b) => block_references_any(&b.block, bindings),
        syn::Expr::Async(a) => block_references_any(&a.block, bindings),
        syn::Expr::Const(c) => block_references_any(&c.block, bindings),
        syn::Expr::Unsafe(u) => block_references_any(&u.block, bindings),
        syn::Expr::TryBlock(tb) => block_references_any(&tb.block, bindings),
        syn::Expr::Loop(l) => block_references_any(&l.body, bindings),
        syn::Expr::Closure(cl) => {
            let mut inner = bindings.clone();
            for input in &cl.inputs {
                remove_pat_bindings(input, &mut inner);
            }
            expr_references_any(&cl.body, &inner)
        }
        syn::Expr::Let(el) => expr_references_any(&el.expr, bindings),
        syn::Expr::If(ei) => {
            let (cond_ref, then_bindings) = cond_references_any(&ei.cond, bindings);
            if cond_ref {
                return true;
            }
            if block_references_any(&ei.then_branch, &then_bindings) {
                return true;
            }
            ei.else_branch
                .as_ref()
                .is_some_and(|(_, branch)| expr_references_any(branch, bindings))
        }
        syn::Expr::While(ew) => {
            let (cond_ref, body_bindings) = cond_references_any(&ew.cond, bindings);
            if cond_ref {
                return true;
            }
            block_references_any(&ew.body, &body_bindings)
        }
        syn::Expr::ForLoop(ef) => {
            if expr_references_any(&ef.expr, bindings) {
                return true;
            }
            let mut body_bindings = bindings.clone();
            remove_pat_bindings(&ef.pat, &mut body_bindings);
            block_references_any(&ef.body, &body_bindings)
        }
        syn::Expr::Match(em) => {
            if expr_references_any(&em.expr, bindings) {
                return true;
            }
            em.arms.iter().any(|arm| {
                let mut arm_bindings = bindings.clone();
                remove_pat_bindings(&arm.pat, &mut arm_bindings);
                arm.guard
                    .as_ref()
                    .is_some_and(|(_, guard)| expr_references_any(guard, &arm_bindings))
                    || expr_references_any(&arm.body, &arm_bindings)
            })
        }
        syn::Expr::Array(ea) => ea.elems.iter().any(|e| expr_references_any(e, bindings)),
        syn::Expr::Assign(ea) => {
            expr_references_any(&ea.left, bindings) || expr_references_any(&ea.right, bindings)
        }
        syn::Expr::Await(ea) => expr_references_any(&ea.base, bindings),
        syn::Expr::Binary(eb) => {
            expr_references_any(&eb.left, bindings) || expr_references_any(&eb.right, bindings)
        }
        syn::Expr::Break(eb) => eb
            .expr
            .as_deref()
            .is_some_and(|e| expr_references_any(e, bindings)),
        syn::Expr::Cast(ec) => expr_references_any(&ec.expr, bindings),
        syn::Expr::Group(eg) => expr_references_any(&eg.expr, bindings),
        syn::Expr::Index(ei) => {
            expr_references_any(&ei.expr, bindings) || expr_references_any(&ei.index, bindings)
        }
        syn::Expr::Macro(em) => tokens_reference_any(em.mac.tokens.clone(), bindings),
        syn::Expr::Paren(ep) => expr_references_any(&ep.expr, bindings),
        syn::Expr::Range(er) => {
            er.start
                .as_deref()
                .is_some_and(|e| expr_references_any(e, bindings))
                || er
                    .end
                    .as_deref()
                    .is_some_and(|e| expr_references_any(e, bindings))
        }
        syn::Expr::RawAddr(er) => expr_references_any(&er.expr, bindings),
        syn::Expr::Reference(er) => expr_references_any(&er.expr, bindings),
        syn::Expr::Repeat(er) => {
            expr_references_any(&er.expr, bindings) || expr_references_any(&er.len, bindings)
        }
        syn::Expr::Return(er) => er
            .expr
            .as_deref()
            .is_some_and(|e| expr_references_any(e, bindings)),
        syn::Expr::Struct(es) => {
            es.fields
                .iter()
                .any(|f| expr_references_any(&f.expr, bindings))
                || es
                    .rest
                    .as_deref()
                    .is_some_and(|e| expr_references_any(e, bindings))
        }
        syn::Expr::Try(et) => expr_references_any(&et.expr, bindings),
        syn::Expr::Tuple(et) => et.elems.iter().any(|e| expr_references_any(e, bindings)),
        syn::Expr::Unary(eu) => expr_references_any(&eu.expr, bindings),
        syn::Expr::Yield(ey) => ey
            .expr
            .as_deref()
            .is_some_and(|e| expr_references_any(e, bindings)),
        syn::Expr::Continue(_)
        | syn::Expr::Infer(_)
        | syn::Expr::Lit(_)
        | syn::Expr::Verbatim(_) => false,
        _ => false,
    }
}

fn tokens_reference_any(stream: TokenStream, bindings: &BTreeSet<String>) -> bool {
    let mut prev_sep = false;
    for tt in stream {
        match tt {
            TokenTree::Group(group) => {
                prev_sep = false;
                if tokens_reference_any(group.stream(), bindings) {
                    return true;
                }
            }
            TokenTree::Ident(ident) => {
                if !prev_sep && bindings.contains(&unraw(&ident)) {
                    return true;
                }
                prev_sep = false;
            }
            TokenTree::Punct(punct) => {
                prev_sep = matches!(punct.as_char(), '.' | ':');
            }
            TokenTree::Literal(_) => {
                prev_sep = false;
            }
        }
    }
    false
}

struct AssertionFinder {
    found: bool,
}

impl<'ast> Visit<'ast> for AssertionFinder {
    fn visit_macro(&mut self, mac: &'ast syn::Macro) {
        if self.found {
            return;
        }
        let Some(last) = mac.path.segments.last() else {
            return;
        };
        let name = last.ident.to_string();
        match name.as_str() {
            "assert_eq" | "assert_ne" => {
                self.found = true;
            }
            "assert" if !is_trivial_assert(&mac.tokens) => {
                self.found = true;
            }
            _ => {}
        }
    }
}

fn is_trivial_assert(tokens: &TokenStream) -> bool {
    let mut first = Vec::new();
    for tt in tokens.clone() {
        if matches!(&tt, TokenTree::Punct(p) if p.as_char() == ',') {
            break;
        }
        first.push(tt);
    }
    let stream: TokenStream = first.into_iter().collect();
    let Ok(expr) = syn::parse2::<syn::Expr>(stream) else {
        return false;
    };
    matches!(
        unwrap_parens(&expr),
        syn::Expr::Lit(syn::ExprLit {
            lit: syn::Lit::Bool(lit_bool),
            ..
        }) if lit_bool.value
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::ast::{Item, Span};
    use crate::domain::parser::parse_program;

    fn first_fn(src: &str) -> FnDecl {
        let program = parse_program(src).unwrap();
        for item in program.items {
            match item {
                Item::Function(f) => return f,
                Item::ImplBlock(b) => {
                    if let Some(m) = b.methods.into_iter().next() {
                        return m;
                    }
                }
                _ => {}
            }
        }
        panic!("no function found in {src}");
    }

    #[test]
    fn classifies_true_and_false_literals() {
        let f = first_fn("fn f(x: i32) -> i32 requires true ensures (true) { x }");
        assert_eq!(
            classify_contract(&f, &f.contracts[0]),
            ContractSubstance::Vacuous(VacuousReason::AlwaysTrue)
        );
        assert_eq!(
            classify_contract(&f, &f.contracts[1]),
            ContractSubstance::Vacuous(VacuousReason::AlwaysTrue)
        );

        let f_false = first_fn("fn f(x: i32) -> i32 requires false ensures false { x }");
        assert_eq!(
            classify_contract(&f_false, &f_false.contracts[0]),
            ContractSubstance::Vacuous(VacuousReason::AlwaysFalse)
        );
        // `ensures false` is an always-failing assertion, never vacuous.
        assert_eq!(
            classify_contract(&f_false, &f_false.contracts[1]),
            ContractSubstance::Substantive
        );
    }

    #[test]
    fn classifies_unbound_and_bound_expressions() {
        let f = first_fn("fn f(x: i32) -> i32 requires 1 == 1 ensures 2 + 2 == 4 { x }");
        assert_eq!(
            classify_contract(&f, &f.contracts[0]),
            ContractSubstance::Vacuous(VacuousReason::Unbound)
        );
        assert_eq!(
            classify_contract(&f, &f.contracts[1]),
            ContractSubstance::Vacuous(VacuousReason::Unbound)
        );

        let good = first_fn(
            "fn f((a, b): (i32, i32)) -> i32 requires a < b ensures result == b - a { b - a }",
        );
        assert_eq!(
            classify_contract(&good, &good.contracts[0]),
            ContractSubstance::Substantive
        );
        assert_eq!(
            classify_contract(&good, &good.contracts[1]),
            ContractSubstance::Substantive
        );
    }

    #[test]
    fn distinguishes_self_const_generics_fields_paths_and_shadowing() {
        let method = first_fn(
            "impl Foo { pub fn get(&self) -> i32 requires self.n > 0 ensures result == self.n { self.n } }",
        );
        assert_eq!(
            classify_contract(&method, &method.contracts[0]),
            ContractSubstance::Substantive
        );
        assert_eq!(
            classify_contract(&method, &method.contracts[1]),
            ContractSubstance::Substantive
        );

        let const_gen = first_fn(
            "fn grid<const N: usize>(xs: [u8; N]) -> usize requires N > 2 ensures result == N { xs.len() }",
        );
        assert_eq!(
            classify_contract(&const_gen, &const_gen.contracts[0]),
            ContractSubstance::Substantive
        );
        assert_eq!(
            classify_contract(&const_gen, &const_gen.contracts[1]),
            ContractSubstance::Substantive
        );

        // Field name `.result` and multi-segment path `foo::x` do not count as references.
        let field_and_path =
            first_fn("fn f(x: i32) -> i32 requires foo::x > 0 ensures other.result > 0 { x }");
        assert_eq!(
            classify_contract(&field_and_path, &field_and_path.contracts[0]),
            ContractSubstance::Vacuous(VacuousReason::Unbound)
        );
        assert_eq!(
            classify_contract(&field_and_path, &field_and_path.contracts[1]),
            ContractSubstance::Vacuous(VacuousReason::Unbound)
        );

        // Local shadowing hides the outer parameter / `result`.
        let shadowed = first_fn(
            "fn f(x: i32) -> i32 requires ({ let x = 1; x > 0 }) ensures (|result: i32| result > 0)(1) { x }",
        );
        assert_eq!(
            classify_contract(&shadowed, &shadowed.contracts[0]),
            ContractSubstance::Vacuous(VacuousReason::Unbound)
        );
        assert_eq!(
            classify_contract(&shadowed, &shadowed.contracts[1]),
            ContractSubstance::Vacuous(VacuousReason::Unbound)
        );

        // Referencing the outer binding in the initializer before shadowing still counts.
        let init_uses_outer =
            first_fn("fn f(x: i32) -> i32 requires ({ let x = x + 1; x > 0 }) { x }");
        assert_eq!(
            classify_contract(&init_uses_outer, &init_uses_outer.contracts[0]),
            ContractSubstance::Substantive
        );

        // Rust 2024 `if let` / `while let` chains shadow on the right-hand side of `&&`.
        let let_chain_shadowed = first_fn(
            "fn f(x: i32) -> i32 requires (if let Some(x) = Some(1) && x > 0 { true } else { false }) { x }",
        );
        assert_eq!(
            classify_contract(&let_chain_shadowed, &let_chain_shadowed.contracts[0]),
            ContractSubstance::Vacuous(VacuousReason::Unbound)
        );

        // Const generic referenced inside an array type argument counts as bound.
        let size_of_const = first_fn(
            "fn f<const N: usize>(xs: [u8; N]) -> usize requires std::mem::size_of::<[u8; N]>() > 0 { xs.len() }",
        );
        assert_eq!(
            classify_contract(&size_of_const, &size_of_const.contracts[0]),
            ContractSubstance::Substantive
        );
    }

    #[test]
    fn parses_no_contract_attributes() {
        let mk = |text: &str, is_inner: bool| Attr {
            text: text.to_string(),
            span: Span::new(1),
            is_inner,
        };
        assert_eq!(
            parse_no_contract(&mk(r#"#[no_contract = "pure delegation"]"#, false)),
            Some(NoContractAttr::Valid("pure delegation".to_string()))
        );
        assert_eq!(
            parse_no_contract(&mk(r#"#[no_contract = ""]"#, false)),
            Some(NoContractAttr::EmptyReason)
        );
        assert_eq!(
            parse_no_contract(&mk(r#"#[no_contract = "   "]"#, false)),
            Some(NoContractAttr::EmptyReason)
        );
        assert_eq!(
            parse_no_contract(&mk("#[no_contract]", false)),
            Some(NoContractAttr::Malformed)
        );
        assert_eq!(
            parse_no_contract(&mk("#[no_contract = 42]", false)),
            Some(NoContractAttr::Malformed)
        );
        assert_eq!(parse_no_contract(&mk("#[no_contract = ]", false)), None);
        assert_eq!(
            parse_no_contract(&mk(r#"#![no_contract = "inner"]"#, true)),
            None
        );
        assert_eq!(parse_no_contract(&mk("#[must_use]", false)), None);
    }

    #[test]
    fn detects_body_assertions() {
        assert!(body_has_assertion(&first_fn(
            "fn p(x: i32) { assert_eq!(x, x); }"
        )));
        assert!(body_has_assertion(&first_fn(
            "fn p(x: i32) { assert!(x == x); }"
        )));
        assert!(!body_has_assertion(&first_fn(
            "fn p(x: i32) { assert!(true); let _ = x; }"
        )));
        assert!(!body_has_assertion(&first_fn(
            "fn p(x: i32) { debug_assert!(x == x); }"
        )));
        assert!(!body_has_assertion(&first_fn(
            "fn p(x: i32) { let _ = x + 1; }"
        )));
    }
}
