//! In [`types`](super): the type of an expression, and the one that several paths,
//! assignments and `break`s agree on.

use syn::Expr;

use crate::domain::macros::Origin;
use crate::domain::scopes::{Construction, Namespace, Resolved};
use crate::domain::symbols::{ARRAY, FieldsOf, Meant, SLICE, Shape, Ty, names_of, names_of_expr};
use crate::domain::word::Word;

use super::bindings::member;
use super::merge::{Joined, agreed, fill_unknown, is_partial, join, known};
use super::std_methods::{deref_type, iteration_item};
use super::{
    Inferrer, Late, RANGE, Target, arg, is_map, is_number, is_sequence, option_of, range_of,
};

impl Inferrer<'_> {
    pub(super) fn all<'e>(&mut self, exprs: impl IntoIterator<Item = &'e Expr>) -> Vec<Option<Ty>> {
        exprs.into_iter().map(|expr| self.expr(expr)).collect()
    }

    /// The type of an expression. The variables bound by a `let` condition stay in scope for the
    /// caller.
    pub(super) fn expr(&mut self, expr: &Expr) -> Option<Ty> {
        let ty = self.type_of(expr);
        if let Some(ty) = ty.as_ref().filter(|ty| ty.is_known()) {
            self.reading.exprs.insert(range_of(expr), ty.clone());
        }
        ty
    }

    fn type_of(&mut self, expr: &Expr) -> Option<Ty> {
        match expr {
            Expr::Path(path) => {
                if let Some(at) = self.variable(path) {
                    return self.vars[at].ty.clone();
                }
                self.passed_on(path);
                self.constructed(&names_of_expr(path), Construction::Value)
            }
            Expr::Lit(lit) => match &lit.lit {
                syn::Lit::Str(_) => Some(Ty::std("str", Vec::new()).referenced()),
                syn::Lit::Bool(_) => Some(Ty::std("bool", Vec::new())),
                syn::Lit::Char(_) => Some(Ty::std("char", Vec::new())),
                syn::Lit::Int(int) if !int.suffix().is_empty() => {
                    Some(Ty::std(int.suffix(), Vec::new()))
                }
                _ => None,
            },
            Expr::Paren(inner) => self.expr(&inner.expr),
            Expr::Group(inner) => self.expr(&inner.expr),
            Expr::Reference(inner) => self.reference_of(&inner.expr),
            Expr::RawAddr(inner) => {
                self.expr(&inner.expr);
                None
            }
            Expr::Unary(unary) => self.unary_of(unary),
            Expr::Field(field) => {
                let base = self.expr(&field.base)?;
                let base = base.pointee();
                let name = member(&field.member);
                if base.is_tuple() {
                    let part = arg(base, name.key().parse().ok()?)?;
                    return Some(if base.by_ref { part.referenced() } else { part });
                }
                let ty = self.symbols.full_field(
                    &FieldsOf::of_struct(&base.type_ref()),
                    &name,
                    Some(base),
                );
                let ty = ty.or_else(|| pipe_of(base, name.key()));
                known(ty.map(|ty| self.bounded(ty)))
            }
            Expr::Index(index) => {
                let base = self.expr(&index.expr);
                let at = self.expr(&index.index);
                let base = base?.pointee().clone();
                if at.is_some_and(|at| at.name == RANGE) {
                    let name = if is_sequence(base.std_key()) {
                        SLICE
                    } else {
                        "str"
                    };
                    return Some(
                        Ty {
                            name: Word::from_source(name),
                            ..base
                        }
                        .owned(),
                    );
                }
                let at = usize::from(is_map(base.std_key()));
                arg(&base, at).filter(|_| is_map(base.std_key()) || is_sequence(base.std_key()))
            }
            Expr::Range(range) => {
                let ends = self.all(range.start.iter().chain(&range.end).map(|end| &**end));
                let of = ends.into_iter().flatten().next();
                Some(Ty::built_in(RANGE, vec![of.unwrap_or_else(Ty::unknown)]))
            }
            Expr::Tuple(parts) => {
                let parts = self.all(&parts.elems);
                Some(Ty::tuple(parts))
            }
            Expr::Array(parts) => {
                let of = self.all(&parts.elems).into_iter().fold(None, join);
                Some(Ty::built_in(ARRAY, vec![of.unwrap_or_else(Ty::unknown)]))
            }
            Expr::Repeat(repeat) => {
                let of = self.expr(&repeat.expr);
                self.expr(&repeat.len);
                Some(Ty::built_in(ARRAY, vec![of.unwrap_or_else(Ty::unknown)]))
            }
            Expr::Cast(cast) => {
                self.expr(&cast.expr);
                self.annotated(&cast.ty)
            }
            Expr::Call(call) => self.call(call),
            Expr::MethodCall(call) => self.method_call(call),
            Expr::Macro(call) => self.macro_call(&call.mac),
            Expr::Try(inner) => self.expr(&inner.expr).and_then(|ty| ty.payload()),
            Expr::Block(inner) if inner.label.is_none() => self.block(&inner.block),
            Expr::Block(inner) => self.labeled_block(inner),
            Expr::Unsafe(inner) => self.block(&inner.block),
            Expr::Const(inner) => self.block(&inner.block),
            Expr::Async(inner) => {
                self.block(&inner.block);
                None
            }
            Expr::Loop(inner) => self.loop_of(inner),
            Expr::If(branch) => {
                let base = self.vars.len();
                self.expr(&branch.cond);
                let ty = self.block(&branch.then_branch);
                self.vars.truncate(base);
                let other = branch
                    .else_branch
                    .as_ref()
                    .and_then(|(_, other)| self.expr(other));
                join(ty, other)
            }
            Expr::While(turn) => {
                let base = self.vars.len();
                self.enter_target(turn.label.as_ref(), false);
                self.expr(&turn.cond);
                self.block(&turn.body);
                self.leave_loop();
                self.vars.truncate(base);
                None
            }
            Expr::ForLoop(turn) => {
                let over = self.expr(&turn.expr);
                let base = self.vars.len();
                self.bind(&turn.pat, over.as_ref().and_then(iteration_item));
                self.enter_target(turn.label.as_ref(), false);
                self.block(&turn.body);
                self.leave_loop();
                self.vars.truncate(base);
                None
            }
            Expr::Let(let_expr) => {
                let ty = self.expr(&let_expr.expr);
                self.bind(&let_expr.pat, ty);
                Some(Ty::std("bool", Vec::new()))
            }
            Expr::Match(choice) => {
                let on = self.expr(&choice.expr);
                let mut ty = None;
                for arm in &choice.arms {
                    let base = self.vars.len();
                    self.bind(&arm.pat, on.clone());
                    if let Some((_, guard)) = &arm.guard {
                        self.expr(guard);
                    }
                    let of_arm = self.expr(&arm.body);
                    ty = join(ty, of_arm);
                    self.vars.truncate(base);
                }
                ty
            }
            Expr::Closure(closure) => {
                self.closure(closure, &[]);
                None
            }
            Expr::Binary(both) => {
                use syn::BinOp;
                let left = self.expr(&both.left);
                let right = self.expr(&both.right);
                match both.op {
                    BinOp::Eq(_)
                    | BinOp::Ne(_)
                    | BinOp::Lt(_)
                    | BinOp::Le(_)
                    | BinOp::Gt(_)
                    | BinOp::Ge(_)
                    | BinOp::And(_)
                    | BinOp::Or(_) => Some(Ty::std("bool", Vec::new())),
                    // The output type of an operator implemented by the program is not looked up.
                    _ => {
                        let is_number = |ty: &Ty| is_number(ty.std_key());
                        let ty = left.filter(|ty| is_number(ty) || ty.std_key() == "String");
                        ty.or(right.filter(is_number)).map(Ty::owned)
                    }
                }
            }
            Expr::Assign(assign) => self.assignment(assign),
            Expr::Return(leave) => {
                self.all(leave.expr.as_deref());
                None
            }
            Expr::Break(leave) => {
                self.leave_by(leave);
                None
            }
            Expr::Await(wait) => {
                self.expr(&wait.base);
                None
            }
            Expr::Struct(literal) => self.struct_of(literal),
            _ => None,
        }
    }

    /// The return type of a closure whose parameters have these types.
    pub(super) fn closure(
        &mut self,
        closure: &syn::ExprClosure,
        given: &[Option<Ty>],
    ) -> Option<Ty> {
        let base = self.vars.len();
        for (at, param) in closure.inputs.iter().enumerate() {
            self.bind(param, given.get(at).cloned().flatten());
        }
        let ty = self.expr(&closure.body);
        self.vars.truncate(base);
        match &closure.output {
            syn::ReturnType::Type(_, output) => {
                self.annotated(output).map(|named| fill_unknown(named, ty))
            }
            syn::ReturnType::Default => ty,
        }
    }
}

/// The types that come from more than one place: what is assigned to a variable later, what a
/// `break` gives, what the fields of a literal tell of its type arguments, and a capability used as
/// a value. A type that these do not determine stays unknown.
///
/// The recursion over a body goes through [`Inferrer::type_of`] and the functions that call it
/// again. What they would keep for these types is in functions of their own, which are not inlined:
/// it would add to the stack that each level of nesting takes.
impl Inferrer<'_> {
    #[inline(never)]
    fn reference_of(&mut self, inner: &Expr) -> Option<Ty> {
        let ty = self.expr(inner);
        ty.or_else(|| self.capability(inner)).map(Ty::referenced)
    }

    #[inline(never)]
    fn unary_of(&mut self, unary: &syn::ExprUnary) -> Option<Ty> {
        let ty = self.expr(&unary.expr);
        match unary.op {
            // `*Struct`: a copy of the capability for an `#[effect] struct`.
            syn::UnOp::Deref(_) => {
                known(ty.map(deref_type)).or_else(|| self.copied_capability(&unary.expr))
            }
            _ => ty.map(Ty::owned),
        }
    }

    #[inline(never)]
    fn loop_of(&mut self, inner: &syn::ExprLoop) -> Option<Ty> {
        self.enter_target(inner.label.as_ref(), false);
        self.block(&inner.body);
        self.leave_target().ty()
    }

    /// Leaves a `while` or a `for`, which have no value.
    #[inline(never)]
    fn leave_loop(&mut self) {
        self.targets.pop();
    }

    #[inline(never)]
    fn assignment(&mut self, assign: &syn::ExprAssign) -> Option<Ty> {
        self.expr(&assign.left);
        let ty = self.expr(&assign.right);
        let ty = self.given_value(&assign.right, ty);
        self.assign(&assign.left, ty);
        None
    }

    #[inline(never)]
    fn struct_of(&mut self, literal: &syn::ExprStruct) -> Option<Ty> {
        let mut given = Vec::new();
        for field in &literal.fields {
            let ty = self.expr(&field.expr);
            given.push((member(&field.member), known(ty)));
        }
        self.all(literal.rest.as_deref());
        let names = names_of(&literal.path);
        let ty = self.constructed(&names, Construction::Literal)?;
        Some(self.with_field_args(ty, &names, Namespace::Type, &given))
    }

    /// Lets the variables of a `let`, those from `base` on, whose types are not complete, get the
    /// rest from assignments.
    #[inline(never)]
    pub(super) fn expect_assignments(&mut self, base: usize, initialized: bool) {
        for var in &self.vars[base..] {
            if var.ty.as_ref().is_none_or(is_partial)
                && let Some(binding) = var.binding.clone()
            {
                self.late.push(Late {
                    binding,
                    initialized,
                    before: None,
                });
            }
        }
    }

    /// The type of a value that is assigned or broken with: `None` alone is an `Option` of
    /// something.
    fn given_value(&self, value: &Expr, ty: Option<Ty>) -> Option<Ty> {
        known(ty).or_else(|| {
            let Expr::Path(path) = value else {
                return None;
            };
            let is_variable = path
                .path
                .get_ident()
                .is_some_and(|name| self.var_named(name).is_some());
            let is_none = path.path.get_ident().is_some_and(|name| name == "None");
            (is_none && !is_variable).then(|| option_of(None)).flatten()
        })
    }

    /// Takes the type of a value for the places it is assigned to. Of a destructuring assignment,
    /// the parts of tuples and arrays are followed.
    fn assign(&mut self, left: &Expr, ty: Option<Ty>) {
        match left {
            Expr::Path(path) => {
                if let Some(name) = path.path.get_ident()
                    && let Some(var) = self.var_named(name)
                {
                    self.assign_variable(var, ty);
                }
            }
            Expr::Paren(inner) => self.assign(&inner.expr, ty),
            Expr::Group(inner) => self.assign(&inner.expr, ty),
            Expr::Tuple(parts) => {
                let whole = ty
                    .filter(|ty| ty.is_tuple() && !ty.by_ref && ty.args.len() == parts.elems.len());
                for (at, part) in parts.elems.iter().enumerate() {
                    let of = whole.as_ref().and_then(|whole| arg(whole, at));
                    self.assign(part, of);
                }
            }
            Expr::Array(parts) => {
                let whole = ty.filter(|ty| ty.name == ARRAY && !ty.by_ref);
                let of = whole.and_then(|whole| arg(&whole, 0));
                for part in &parts.elems {
                    self.assign(part, of.clone());
                }
            }
            _ => {}
        }
    }

    fn assign_variable(&mut self, var: usize, ty: Option<Ty>) {
        let Some(binding) = &self.vars[var].binding else {
            return;
        };
        let Some(at) = self.late.iter().rposition(|late| late.binding == *binding) else {
            return;
        };
        let now = self.vars[var].ty.clone();
        // A reference is coerced to the type of the first value, which may not be known.
        let coerced = |ty: &Ty| ty.by_ref && now.is_none() && self.late[at].initialized;
        let joined = ty.filter(|ty| !coerced(ty)).and_then(|ty| match &now {
            Some(now) => agreed(now.clone(), ty),
            None => Some(ty),
        });
        match joined {
            Some(joined) => {
                self.late[at].before.get_or_insert(now);
                self.vars[var].ty = Some(joined);
            }
            None => {
                if let Some(before) = self.late.remove(at).before {
                    self.vars[var].ty = before;
                }
            }
        }
    }

    fn label_of(&self, label: &syn::Lifetime) -> (Word, Origin) {
        (Word::of(&label.ident), self.origin_of(&label.ident))
    }

    #[inline(never)]
    fn enter_target(&mut self, label: Option<&syn::Label>, is_block: bool) {
        let label = label.map(|label| self.label_of(&label.name));
        self.targets.push(Target {
            label,
            is_block,
            value: Joined::Nothing,
        });
    }

    /// The values that left it.
    fn leave_target(&mut self) -> Joined {
        let target = self.targets.pop();
        target.map_or(Joined::Lost, |target| target.value)
    }

    #[inline(never)]
    fn leave_by(&mut self, leave: &syn::ExprBreak) {
        let value = leave.expr.as_deref().map(|value| {
            let ty = self.expr(value);
            self.given_value(value, ty)
        });
        let label = leave.label.as_ref().map(|label| self.label_of(label));
        let target = self.targets.iter_mut().rev().find(|target| match &label {
            Some(label) => target.label.as_ref() == Some(label),
            None => !target.is_block,
        });
        if let Some(target) = target {
            target.value.add(value.flatten());
        }
    }

    /// The type of the last expression of the block, which the values of its `break`s complete. If
    /// it has none, that of the `break`s.
    #[inline(never)]
    fn labeled_block(&mut self, inner: &syn::ExprBlock) -> Option<Ty> {
        self.enter_target(inner.label.as_ref(), true);
        let last = self.block(&inner.block);
        let broken = self.leave_target().ty();
        match (known(last.clone()), broken) {
            (Some(last), Some(broken)) => Some(agreed(last.clone(), broken).unwrap_or(last)),
            (None, Some(broken)) => Some(broken),
            (_, None) => last,
        }
    }

    /// Adds the type arguments that the fields of a new struct or variant determine, if it is known
    /// which declaration it is of. `given` are the types of the values of the fields.
    pub(super) fn with_field_args(
        &self,
        mut ty: Ty,
        names: &[Word],
        namespace: Namespace,
        given: &[(Word, Option<Ty>)],
    ) -> Ty {
        let is_one = matches!(self.symbols.declarations(&ty), Meant::One(_));
        if !ty.args.is_empty() || !is_one {
            return ty;
        }
        let of = ty.type_ref();
        let owner = match self.scopes.shape(names, namespace, self.owner.as_ref()) {
            Shape::Struct(home) if home == ty.home => FieldsOf::of_struct(&of),
            Shape::Variant { of: home, name } if home == ty.home => {
                FieldsOf::of_variant(&of, &name)
            }
            _ => return ty,
        };
        // An argument that holds a linear value stays unknown: with it, the false positives that
        // the check of linear values has, such as for a value that is taken out of a container or
        // passes through an `enum`, would reach such a struct as well.
        let given = given.iter().map(|(field, ty)| {
            let ty = ty.clone().filter(|ty| !self.symbols.is_linear(ty));
            (field.clone(), ty)
        });
        let given: Vec<_> = given.collect();
        ty.args = self.symbols.constructed_type(&owner, &given).args;
        ty
    }

    /// The type of the capability that a path in value position names: an effect, or a type
    /// parameter that one bounds.
    fn capability(&self, value: &Expr) -> Option<Ty> {
        let Expr::Path(path) = value else {
            return None;
        };
        if path.qself.is_some() {
            return None;
        }
        let names = names_of_expr(path);
        let is_variable = path
            .path
            .get_ident()
            .is_some_and(|name| self.var_named(name).is_some());
        let is_local = matches!(
            self.scopes.resolve(&names, Namespace::Value),
            Resolved::Local(_)
        );
        if is_variable || is_local {
            return None;
        }
        let written = syn::Type::Path(syn::TypePath {
            qself: None,
            path: path.path.clone(),
        });
        let ty = self.annotated(&written)?;
        let effect = self.symbols.effect_of(&ty.type_ref())?;
        let is_type = self.symbols.is_program_type(&ty);
        (!is_type || self.symbols.is_port_struct(effect)).then_some(ty)
    }

    fn copied_capability(&self, value: &Expr) -> Option<Ty> {
        let ty = self.capability(value)?;
        let effect = self.symbols.effect_of(&ty.type_ref())?;
        self.symbols.is_port_struct(effect).then_some(ty)
    }
}

/// `child.stdin` and the like.
fn pipe_of(on: &Ty, field: &str) -> Option<Ty> {
    let pipe = match field {
        "stdin" => "ChildStdin",
        "stdout" => "ChildStdout",
        "stderr" => "ChildStderr",
        _ => return None,
    };
    (on.std_key() == "Child").then(|| Ty::std("Option", vec![Ty::std(pipe, Vec::new())]))
}
