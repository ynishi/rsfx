//! In [`types`](super): the return type of a call.
//!
//! ```text
//! a call --> Returns::Before ---> a table of return types, or the methods of the standard library
//!        \-> Returns::Callees --> what it leads to (kept) --> a function of the program: its type
//!                                                        \--> a constructor of the standard
//!                                                         |    library: the type that it is of
//!                                                         \-> otherwise: the same methods, by the
//!                                                             path that it resolves to
//! ```

use std::rc::Rc;

use syn::Expr;

use crate::domain::callees::{self, Callees, PathUse, Returned, Site, Target, Unsure, Why};
use crate::domain::linear_parts::clone_copies_reference;
use crate::domain::members::Members;
use crate::domain::scopes::{Construction, LocalItem, Namespace, Resolved, Scopes};
use crate::domain::symbols::{Reference, Ty, names_of_expr, names_with_type};
use crate::domain::word::Word;

use super::merge::known;
use super::std_methods::{is_std, iteration_item, owned_clone};
use super::{
    Asking, Declares, ITERATOR, Inferrer, RANGE, Returns, is_container, is_map, is_number,
    is_sequence, is_set, iterator_of, option_of,
};

impl Inferrer<'_> {
    /// The return type of an argument that is called with values of these types.
    pub(super) fn callable_return(
        &mut self,
        arg: Option<&Expr>,
        given: &[Option<Ty>],
    ) -> Option<Ty> {
        match arg? {
            Expr::Closure(closure) => self.closure(closure, given),
            Expr::Path(path) => {
                if self.variable(path).is_some() {
                    return None;
                }
                let names = names_of_expr(path);
                match self.returns {
                    Returns::Callees(asking) => self.passed_to(path, &names, given, asking),
                    Returns::Before(_) => {
                        self.standard_passed(&names, &names, given.first().cloned().flatten())
                    }
                }
            }
            other => {
                self.expr(other);
                None
            }
        }
    }

    /// The return type of a passed function that is called with `first`, where it is one of the
    /// standard library or one that the path alone tells. The functions of the standard library are
    /// looked up by `names`, and `written` is the path in the text, the only one that can be
    /// resolved here.
    #[inline(always)]
    fn standard_passed(&self, names: &[Word], written: &[Word], first: Option<Ty>) -> Option<Ty> {
        match names.last()?.key() {
            "Some" => option_of(first),
            "Ok" => Some(Ty::std(
                "Result",
                vec![first.unwrap_or_else(Ty::unknown), Ty::unknown()],
            )),
            "clone" => first.map(Ty::owned),
            "to_owned" => first.map(owned_clone),
            "to_string" => Some(Ty::std("String", Vec::new())),
            _ => self.path_return(written),
        }
    }

    /// The return type of a call of this path, inferred from the path alone.
    fn path_return(&self, names: &[Word]) -> Option<Ty> {
        let found = match self.scopes.resolve(names, Namespace::Value) {
            Resolved::Local(LocalItem::Function(ret)) => return known(ret),
            Resolved::Local(_) => return self.constructed(names, Construction::Call),
            Resolved::Outside(found) => found,
        };
        // `callees` was asked before: a function of the program is not looked for here.
        if let Returns::Before(table) = self.returns
            && let Some(ty) = table.of_path(&found, self.owner.as_ref(), &self.bounds)
        {
            return known(Some(ty));
        }
        // `Effect::op(..)`
        let op = found.iter().find_map(|found| match found.path.as_slice() {
            [.., effect, op] => self
                .symbols
                .op(self.symbols.effect_at(&found.module, effect)?, op)?
                .ret
                .clone(),
            _ => None,
        });
        if op.is_some() {
            return op;
        }
        if let Some(ty) = self.constructed(names, Construction::Call) {
            return Some(ty);
        }
        let [.., _, name] = names else {
            return None;
        };
        let ty = self
            .symbols
            .resolve_type(Ty::written(names[..names.len() - 1].to_vec()), self.module);
        (is_constructor(name) && is_constructible(&ty)).then_some(ty)
    }

    /// It is recursive through the arguments, as [`Self::method_call`] is through the receiver as
    /// well, and a body may have a long chain of them. What is kept to find the type of one call is
    /// in functions that are not recursive, whoever is asked what the call returns.
    pub(super) fn call(&mut self, call: &syn::ExprCall) -> Option<Ty> {
        let given = self.all(&call.args);
        let Expr::Path(path) = &*call.func else {
            self.expr(&call.func);
            return None;
        };
        self.path_called(path, given)
    }

    /// The type of a call of this path with arguments of these types.
    #[inline(never)]
    fn path_called(&mut self, path: &syn::ExprPath, given: Vec<Option<Ty>>) -> Option<Ty> {
        if let Returns::Callees(asking) = self.returns {
            return self.path_of_callees(path, given, asking);
        }
        let names = names_of_expr(path);
        if let Some(name) = path.path.get_ident()
            && let Some(var) = self.var_named(name)
            && self.vars[var].certainty.is_variable(true)
        {
            self.variable(path);
            return None;
        }
        self.standard_call(&names, &names, given)
    }

    /// The type of a call of this path with arguments of these types, where it is one of the
    /// standard library or one that the path alone tells. `names` and `written` as in
    /// [`Self::standard_passed`].
    fn standard_call(
        &mut self,
        names: &[Word],
        written: &[Word],
        given: Vec<Option<Ty>>,
    ) -> Option<Ty> {
        let first = given.first().cloned().flatten();
        let or_unknown = |ty: Option<Ty>| ty.unwrap_or_else(Ty::unknown);
        match names.iter().map(Word::key).collect::<Vec<_>>().as_slice() {
            ["Some"] => option_of(first),
            ["Ok"] => Some(Ty::std("Result", vec![or_unknown(first), Ty::unknown()])),
            ["Err"] => Some(Ty::std("Result", vec![Ty::unknown(), or_unknown(first)])),
            [.., of @ ("Box" | "Rc" | "Arc"), "new"] => Some(Ty::std(of, vec![or_unknown(first)])),
            [.., "Rc" | "Arc" | "Clone", "clone"] => first.map(|ty| {
                // `Clone::clone(&x)` of a reference `x`.
                match clone_copies_reference(self.symbols, &ty) {
                    true => ty,
                    false => ty.owned(),
                }
            }),
            [.., "mem", "take" | "replace"] => first.map(Ty::owned),
            [.., "iter", "once"] => iterator_of(first),
            [.., "from" | "from_iter"] if names.len() > 1 => {
                let constructed = self.path_return(written)?;
                Some(self.with_items(constructed, first.as_ref()))
            }
            _ => self.path_call(written, given),
        }
    }

    pub(super) fn method_call(&mut self, call: &syn::ExprMethodCall) -> Option<Ty> {
        let ty = self.expr(&call.receiver);
        match self.method_on(call, ty) {
            Method::Gives(ty) => {
                self.all(&call.args);
                ty
            }
            Method::OfStandard(on) => self.standard_method(call, on),
        }
    }

    /// What is known of a method call on a value of the type `ty` without its arguments.
    #[inline(never)]
    fn method_on(&mut self, call: &syn::ExprMethodCall, ty: Option<Ty>) -> Method {
        let (name, ty) = (Word::of(&call.method), known(ty));
        let at = call.method.span().byte_range().start;
        let returned = match self.returns {
            Returns::Callees(asking) => {
                let target = self.ask_method(asking.callees, ty.as_ref(), &name);
                let is_of_alias = asking.takes_aliases
                    && matches!(
                        *target,
                        Target::Functions {
                            why: Why::OrAlias,
                            ..
                        }
                    );
                let returned = match is_of_alias {
                    true => Returned::Standard,
                    false => Self::returned(asking, &target, &[]),
                };
                self.keep(Some(at), target);
                returned
            }
            Returns::Before(_) => Returned::Standard,
        };
        let Some(ty) = ty else {
            return Method::Gives(self.by_method_name(&name, None));
        };
        self.reading.receivers.insert(at, ty.clone());
        if matches!(name.key(), "clone" | "to_owned") && clone_copies_reference(self.symbols, &ty) {
            return Method::Gives(Some(ty));
        }
        match returned {
            Returned::Type(ty) => return Method::Gives(known(Some(self.bounded(ty)))),
            Returned::NotKnown => return Method::Gives(None),
            Returned::Standard => {}
        }
        // `clone` on an `Rc` clones the `Rc`, not its pointee.
        let on = if name == "clone" { &ty } else { ty.pointee() };
        if self.symbols.is_program_type(on) || !is_std(on.std_key()) {
            let of_table = match self.returns {
                Returns::Before(table) => table.of_method(on, &name),
                Returns::Callees(_) => None,
            };
            let of_table = known(of_table.map(|ty| self.bounded(ty)));
            return Method::Gives(of_table.or_else(|| self.by_method_name(&name, Some(on))));
        }
        let mut on = on.clone();
        on.by_ref |= ty.by_ref;
        Method::OfStandard(on)
    }

    /// The type of a method call on a value of a type of the standard library.
    #[inline(always)]
    fn standard_method(&mut self, call: &syn::ExprMethodCall, on: Ty) -> Option<Ty> {
        let name = Word::of(&call.method);
        let given = match on.std_key() {
            "Option" | "Result" => self.on_wrapper(call, name.key(), &on),
            ITERATOR | "Iterator" | RANGE => self.on_iterator(call, name.key(), &on),
            "str" | "String" => self.on_text(call, name.key()),
            _ => self.on_container(call, name.key(), &on),
        };
        given.unwrap_or_else(|| {
            self.all(&call.args);
            self.by_method_name(&name, Some(&on))
        })
    }
}

/// What the receiver of a method call and the name of the method tell of the call.
enum Method {
    /// The type that it gives, which does not depend on the arguments.
    Gives(Option<Ty>),
    /// It is a method of this type of the standard library, whose type may depend on them.
    OfStandard(Ty),
}

/// The calls that are asked about ([`Returns::Callees`]).
impl<'a> Inferrer<'a> {
    /// The type of a call of a path: its target is asked for, and kept.
    #[inline(never)]
    fn path_of_callees(
        &mut self,
        path: &syn::ExprPath,
        given: Vec<Option<Ty>>,
        asking: Asking<'_>,
    ) -> Option<Ty> {
        let at = name_at(&path.path);
        if let Some(name) = path.path.get_ident()
            && let Some(var) = self.var_named(name)
            && self.vars[var].certainty.is_variable(true)
        {
            self.variable(path);
            self.keep(at, Rc::new(Target::Unknown(Unsure::Path)));
            return None;
        }
        let names = names_of_expr(path);
        let expected = at.and_then(|at| self.expected.remove(&at));
        let expected = expected.as_ref();
        let target = self.ask_path(asking.callees, path, &names, &given, expected, true);
        self.keep(at, Rc::clone(&target));
        match Self::returned(asking, &target, &given) {
            Returned::Type(made) if matches!(*target, Target::Makes(..)) => {
                let args = numbered(given);
                Some(self.with_field_args(made, &names, Namespace::Value, &args))
            }
            Returned::Type(ty) => Some(ty),
            Returned::NotKnown => None,
            Returned::Standard => {
                let first = given.first().and_then(Option::as_ref);
                match self.made_outside(&target, &names, first) {
                    Some(made) => Some(made),
                    None => self.standard_call(looked_up(&target, &names), &names, given),
                }
            }
        }
    }

    /// [`Self::callable_return`] of a path.
    #[inline(never)]
    fn passed_to(
        &mut self,
        path: &syn::ExprPath,
        names: &[Word],
        given: &[Option<Ty>],
        asking: Asking<'_>,
    ) -> Option<Ty> {
        let target = self.ask_path(asking.callees, path, names, given, None, false);
        self.keep(name_at(&path.path), Rc::clone(&target));
        match Self::returned(asking, &target, given) {
            Returned::Type(ty) => Some(ty),
            Returned::NotKnown => None,
            Returned::Standard => self.made_outside(&target, names, None).or_else(|| {
                let first = given.first().cloned().flatten();
                self.standard_passed(looked_up(&target, names), names, first)
            }),
        }
    }

    /// Keeps the target of a path that is used as a value.
    #[inline(never)]
    pub(super) fn passed_on(&mut self, path: &syn::ExprPath) {
        let Returns::Callees(asking) = self.returns else {
            return;
        };
        let names = names_of_expr(path);
        let target = self.ask_path(asking.callees, path, &names, &[], None, false);
        self.keep(name_at(&path.path), target);
    }

    /// Notes the annotation of a `let` whose value is a call, which may be all that tells what
    /// `Self` is in it.
    #[inline(never)]
    pub(super) fn expect_annotated(&mut self, local: &syn::Local) {
        if !matches!(self.returns, Returns::Callees(..)) {
            return;
        }
        let (syn::Pat::Type(typed), Some(init)) = (&local.pat, &local.init) else {
            return;
        };
        let mut value = &*init.expr;
        loop {
            value = match value {
                Expr::Paren(inner) => &inner.expr,
                Expr::Group(inner) => &inner.expr,
                _ => break,
            };
        }
        let Expr::Call(call) = value else {
            return;
        };
        let Expr::Path(path) = &*call.func else {
            return;
        };
        if let Some((at, ty)) = name_at(&path.path).zip(self.annotated(&typed.ty)) {
            self.expected.insert(at, ty);
        }
    }

    /// [`callees::return_type`] with arguments of these types.
    #[inline(never)]
    fn returned(asking: Asking<'_>, target: &Target, given: &[Option<Ty>]) -> Returned {
        let args: Vec<Option<&Ty>> = given.iter().map(Option::as_ref).collect();
        callees::return_type(asking.callees.symbols(), target, asking.wanted, &args)
    }

    /// The type that a constructor of the standard library makes, called with `first`: the type that
    /// the target is a function of. The path of the target is not resolved again, as its names may
    /// mean something else here. An alias in the `written` path may have the type arguments
    /// (`Names::new()`, with `type Names = Vec<u8>`), which the target does not have.
    #[inline(never)]
    fn made_outside(&self, target: &Target, written: &[Word], first: Option<&Ty>) -> Option<Ty> {
        let Target::Outside { path, on: Some(on) } = target else {
            return None;
        };
        let [.., of, name] = path.as_slice() else {
            return None;
        };
        // Through a trait, the path does not have the name of the type.
        if *of != on.name || !is_constructor(name) || !is_constructible(on) {
            return None;
        }
        let by_alias = || {
            let (_, of) = written.split_last()?;
            let of = Ty::written(of.to_vec());
            let of = self.scopes.resolve_type(of, self.owner.as_ref());
            (!of.args.is_empty() && of.std_key() == on.std_key()).then_some(of)
        };
        let aliased = match on.args.is_empty() {
            true => by_alias(),
            false => None,
        };
        let made = aliased.unwrap_or_else(|| (**on).clone()).owned();
        Some(match name.key() {
            "from" | "from_iter" => self.with_items(made, first),
            _ => made,
        })
    }

    fn keep(&mut self, at: Option<usize>, target: Rc<Target>) {
        if let Some(at) = at
            && let Some(targets) = &mut self.reading.targets
        {
            targets.insert(at, target);
        }
    }

    /// Not inlined, as the two that ask: they are called in the recursion over a body.
    #[inline(never)]
    fn ask_method(&self, callees: &Callees<'_>, on: Option<&Ty>, name: &Word) -> Rc<Target> {
        callees::of_method(callees, &self.site(), on, name)
    }

    #[inline(never)]
    fn ask_path(
        &self,
        callees: &Callees<'_>,
        path: &syn::ExprPath,
        names: &[Word],
        given: &[Option<Ty>],
        expected: Option<&Ty>,
        is_called: bool,
    ) -> Rc<Target> {
        let qualified = path.qself.as_ref().filter(|qself| qself.position > 0);
        let qualified = qualified.map(|qself| Ty::of(&qself.ty));
        // `<[u8]>::to_vec`, `<&Hand>::make`: the path goes through the type, which is named as
        // [`names`](crate::domain::names) names it.
        let through = path.qself.as_ref().filter(|qself| qself.position == 0);
        let with_type = through.map(|_| names_with_type(path));
        let is_of_reference = through.is_some_and(|qself| {
            let of = Ty::of(&qself.ty);
            of.by_ref && of.reference == Reference::Shared
        });
        let args = given.iter();
        let args = args.map(|ty| ty.as_ref().filter(|ty| ty.is_known()));
        let args: Vec<Option<&Ty>> = args.collect();
        let used = PathUse {
            names: with_type.as_deref().unwrap_or(names),
            qualified: qualified.as_ref(),
            args: &args,
            expected,
            is_called,
            is_of_reference,
        };
        callees::of_path(callees, &self.site(), &used)
    }

    /// Where the inferrer is.
    fn site(&self) -> Site<'_, 'a> {
        Site {
            module: self.module,
            scopes: Some(&self.scopes),
            members: Some(self.members()),
            owner: self.owner.as_ref(),
            bounds: &self.bounds,
            open: &self.open,
            std_traits_by_path: match self.returns {
                Returns::Callees(asking) => asking.std_traits_by_path,
                Returns::Before(_) => false,
            },
            only_certain: match self.returns {
                Returns::Callees(asking) => asking.only_certain,
                Returns::Before(_) => false,
            },
        }
    }

    /// What [`Declares`] holds.
    pub(super) fn members(&self) -> &Members {
        match &self.declares {
            Declares::Body { block, members } => members.get_or_init(|| {
                let text = self.scopes.text().clone();
                Members::of_body(block, Scopes::new(self.symbols, self.module, text))
            }),
            Declares::Text(members) => members,
        }
    }
}

/// The position of the name that a path calls: that of its last segment.
fn name_at(path: &syn::Path) -> Option<usize> {
    let last = path.segments.last()?;
    Some(last.ident.span().byte_range().start)
}

/// The path to look up among those of the standard library: the one that it resolves to, if it is
/// of the standard library or of another crate, not the one that is written.
fn looked_up<'p>(target: &'p Target, written: &'p [Word]) -> &'p [Word] {
    match target {
        Target::Outside { path, .. } => path,
        _ => written,
    }
}

fn is_constructor(name: &Word) -> bool {
    matches!(
        name.key(),
        "new" | "with_capacity" | "from" | "from_iter" | "default"
    )
}

/// Whether it is a type of the standard library that a function of it with one of these names
/// returns.
fn is_constructible(ty: &Ty) -> bool {
    is_sequence(ty.std_key())
        || is_set(ty.std_key())
        || is_map(ty.std_key())
        || is_number(ty.std_key())
        || ty.std_key() == "String"
}

/// The arguments of a call that makes a struct or a variant, by the number of the field.
fn numbered(args: Vec<Option<Ty>>) -> Vec<(Word, Option<Ty>)> {
    let args = args.into_iter().enumerate();
    let args = args.map(|(at, ty)| (Word::from_source(&at.to_string()), known(ty)));
    args.collect()
}

/// Not inlined, as it is called in the recursion over a body: [`expressions`](super::expressions)
/// tells why.
impl Inferrer<'_> {
    /// The type of a call of a path that is no function of the standard library: `args` are the
    /// types of its arguments.
    #[inline(never)]
    fn path_call(&self, names: &[Word], args: Vec<Option<Ty>>) -> Option<Ty> {
        let ty = self.path_return(names)?;
        Some(self.with_field_args(ty, names, Namespace::Value, &numbered(args)))
    }

    /// The type that `from` or `from_iter` makes of a value of the type `first`: a container of the
    /// standard library without type arguments gets those of its items.
    #[inline(never)]
    fn with_items(&self, made: Ty, first: Option<&Ty>) -> Ty {
        let item = first
            .filter(|_| made.args.is_empty())
            .and_then(iteration_item);
        let is_std = is_container(made.std_key()) && !self.symbols.is_program_type(&made);
        match item.filter(|_| is_std) {
            Some(item) if is_map(made.std_key()) => Ty {
                args: item.args,
                ..made
            },
            Some(item) => Ty {
                args: vec![item],
                ..made
            },
            None => made,
        }
    }
}
