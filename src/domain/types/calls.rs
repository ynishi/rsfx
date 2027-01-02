//! In [`types`](super): the return type of a call.

use syn::Expr;

use crate::domain::linear_parts::clone_copies_reference;
use crate::domain::scopes::{Construction, LocalItem, Namespace, Resolved};
use crate::domain::symbols::{Ty, names_of_expr};
use crate::domain::word::Word;

use super::merge::known;
use super::std_methods::{is_std, iteration_item, owned_clone};
use super::{
    ITERATOR, Inferrer, RANGE, is_container, is_map, is_number, is_sequence, is_set, iterator_of,
    option_of,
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
                let first = given.first().cloned().flatten();
                match names.last()?.key() {
                    "Some" => option_of(first),
                    "Ok" => Some(Ty::std(
                        "Result",
                        vec![first.unwrap_or_else(Ty::unknown), Ty::unknown()],
                    )),
                    "clone" => first.map(Ty::owned),
                    "to_owned" => first.map(owned_clone),
                    "to_string" => Some(Ty::std("String", Vec::new())),
                    _ => self.path_return(&names),
                }
            }
            other => {
                self.expr(other);
                None
            }
        }
    }

    /// The return type of a call of this path, inferred from the path alone.
    fn path_return(&self, names: &[Word]) -> Option<Ty> {
        let found = match self.scopes.resolve(names, Namespace::Value) {
            Resolved::Local(LocalItem::Function(ret)) => return known(ret),
            Resolved::Local(_) => return self.constructed(names, Construction::Call),
            Resolved::Outside(found) => found,
        };
        if let Some(ty) = self
            .returns
            .of_path(&found, self.owner.as_ref(), &self.bounds)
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
        let is_constructor = matches!(
            name.key(),
            "new" | "with_capacity" | "from" | "from_iter" | "default"
        );
        let is_std = is_sequence(ty.std_key())
            || is_set(ty.std_key())
            || is_map(ty.std_key())
            || is_number(ty.std_key());
        (is_constructor && (is_std || ty.std_key() == "String")).then_some(ty)
    }

    pub(super) fn call(&mut self, call: &syn::ExprCall) -> Option<Ty> {
        let given = self.all(&call.args);
        let Expr::Path(path) = &*call.func else {
            self.expr(&call.func);
            return None;
        };
        let names = names_of_expr(path);
        if let Some(name) = path.path.get_ident()
            && let Some(var) = self.var_named(name)
            && self.vars[var].certainty.is_variable(true)
        {
            self.variable(path);
            return None;
        }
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
                let constructed = self.path_return(&names)?;
                let item = first
                    .as_ref()
                    .filter(|_| constructed.args.is_empty())
                    .and_then(iteration_item);
                let is_std = is_container(constructed.std_key())
                    && !self.symbols.is_program_type(&constructed);
                Some(match item.filter(|_| is_std) {
                    Some(item) if is_map(constructed.std_key()) => Ty {
                        args: item.args,
                        ..constructed
                    },
                    Some(item) => Ty {
                        args: vec![item],
                        ..constructed
                    },
                    None => constructed,
                })
            }
            _ => self.path_call(&names, given),
        }
    }

    pub(super) fn method_call(&mut self, call: &syn::ExprMethodCall) -> Option<Ty> {
        let name = Word::of(&call.method);
        let ty = known(self.expr(&call.receiver));
        let Some(ty) = ty else {
            self.all(&call.args);
            return self.by_method_name(&name, None);
        };
        self.reading
            .receivers
            .insert(call.method.span().byte_range().start, ty.clone());
        if self.is_clone_of_reference(&name, &ty) {
            return self.same_reference(call, &ty);
        }
        // `clone` on an `Rc` clones the `Rc`, not its pointee.
        let on = if name == "clone" { &ty } else { ty.pointee() };
        if self.symbols.is_program_type(on) || !is_std(on.std_key()) {
            let on = on.clone();
            self.all(&call.args);
            let ty = self.returns.of_method(&on, &name);
            return known(ty.map(|ty| self.bounded(ty)))
                .or_else(|| self.by_method_name(&name, Some(&on)));
        }
        let mut on = on.clone();
        on.by_ref |= ty.by_ref;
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

    /// Whether the call only copies a reference. It and [`Self::same_reference`] are apart from
    /// [`Self::method_call`], which is recursive, to keep its frame small.
    fn is_clone_of_reference(&self, name: &Word, ty: &Ty) -> bool {
        matches!(name.key(), "clone" | "to_owned") && clone_copies_reference(self.symbols, ty)
    }

    fn same_reference(&mut self, call: &syn::ExprMethodCall, ty: &Ty) -> Option<Ty> {
        self.all(&call.args);
        Some(ty.clone())
    }
}

/// Not inlined, as it is called in the recursion over a body: [`expressions`](super::expressions)
/// tells why.
impl Inferrer<'_> {
    /// The type of a call of a path that is no function of the standard library: `args` are the
    /// types of its arguments.
    #[inline(never)]
    fn path_call(&self, names: &[Word], args: Vec<Option<Ty>>) -> Option<Ty> {
        let ty = self.path_return(names)?;
        let args = args.into_iter().enumerate();
        let args = args.map(|(at, ty)| (Word::from_source(&at.to_string()), known(ty)));
        let args: Vec<_> = args.collect();
        Some(self.with_field_args(ty, names, Namespace::Value, &args))
    }
}
