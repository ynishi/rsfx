//! In [`flow`](super): a call of a function, a method or an operation: where it leads, and its
//! arguments.

use super::containers::makes_empty;
use super::{ArgsEnd, CapabilityArg, ClosureHint, Count, Declared, OPERATION, Place, Walk};
use crate::domain::ast::Effect;
use crate::domain::edits::Spot;
use crate::domain::linear_parts::clone_copies_reference;
use crate::domain::members::{Members, Method};
use crate::domain::scopes::Scopes;
use crate::domain::std_effects::{io_function, outside};
use crate::domain::symbols::{
    Callee, FieldsOf, FnSig, Found, Open, Receiver, Symbols, Ty, names_of_expr,
};
use crate::domain::types::{is_container, is_inserting};
use crate::domain::word::{Word, joined};
use crate::domain::{symbols, types};
use anyhow::Result;
use proc_macro2::Span;
use std::rc::Rc;
use syn::Expr;
use syn::punctuated::Punctuated;
use syn::spanned::Spanned;

/// The method `name` of a value of the type `ty`, or if that has none, of the `Deref` target of the
/// type: any method of this name, because it is not known which type that is.
fn method_behind<'s>(symbols: &'s Symbols, ty: Option<&Ty>, name: &Word) -> Callee<'s> {
    match symbols.method(ty, name) {
        Callee::Unknown if !ty.is_some_and(|ty| types::is_std(ty.pointee().std_key())) => {
            symbols.method(None, name)
        }
        callee => callee,
    }
}

impl<'a> Walk<'a> {
    pub(super) fn call(&mut self, call: &syn::ExprCall) -> Option<Ty> {
        let line = self.line(call.func.span());
        let args = ArgsEnd::of(&call.args);
        let Expr::Path(path) = &*call.func else {
            self.value(&call.func, false);
            self.values(&call.args);
            return None;
        };
        let names = names_of_expr(path);
        let callee = joined(&names);
        let last = names.last().map_or("", Word::key);

        if let Some(name) = path.path.get_ident()
            && self.root(name).is_some()
        {
            self.values(&call.args);
            // A parameter of a function in the body is not the closure of the same name around it.
            let var = self.var_at(name).map(|var| &self.state.vars[var].name);
            if var.is_some_and(|name| self.closure_params.contains(name)) {
                let own = self.symbols.capabilities(&self.func.effects, &self.open);
                let own = own.into_iter().map(|(effect, is_mut)| CapabilityArg {
                    effect,
                    is_mut,
                    is_open: false,
                });
                let given: Vec<CapabilityArg> = own.collect();
                self.pass_capabilities(&given, &callee, line, call.paren_token, args);
            }
            return None;
        }

        // `Effect::op(..)`: a call on the capability.
        let symbols = self.symbols;
        let value = self.text.scopes.value(&names);
        let found = &value.found;
        let effect = found
            .iter()
            .filter(|_| names.len() >= 2)
            .filter_map(|found| Some((&found.module, found.path.iter().rev().nth(1)?)))
            .find_map(|(module, name)| self.effect_named(module, name))
            .cloned();
        let mut on_struct = None;
        let effect = effect.filter(|effect| {
            if !symbols.is_port_struct(effect) {
                return true;
            }
            on_struct = names
                .last()
                .and_then(|last| symbols.struct_op(effect, last));
            on_struct.is_some()
        });
        if let Some(effect) = effect {
            return self.operation_call(call, path, &callee, &effect, on_struct);
        }

        if matches!(last, "Ok" | "Some") && call.args.len() == 1 {
            let inner = self.values(&call.args).remove(0)?;
            let wrapper = if last == "Ok" { "Result" } else { "Option" };
            return Some(Ty::std(wrapper, vec![inner]));
        }

        match value.callee(self.owner_type.as_ref()) {
            Callee::Std(effect) => {
                self.args(&call.args, None);
                self.call_std(&effect, &callee, line);
                None
            }
            Callee::Known(sig) => {
                self.args(&call.args, Some(&sig));
                self.call_known(&sig, &callee, line, call.paren_token, args);
                sig.ret.clone()
            }
            Callee::Ambiguous => {
                self.args(&call.args, None);
                self.ambiguous(&callee, line);
                None
            }
            Callee::Unknown => self.unknown_call(call, &names, found),
        }
    }

    /// `Effect::op(..)`. `on_struct` is the operation, if the effect is a struct of ports.
    fn operation_call(
        &mut self,
        call: &syn::ExprCall,
        path: &syn::ExprPath,
        callee: &str,
        effect: &Effect,
        on_struct: Option<symbols::OpSig>,
    ) -> Option<Ty> {
        let line = self.line(call.func.span());
        let args = ArgsEnd::of(&call.args);
        let last = Word::of(&path.path.segments.last()?.ident);
        let mut traits = std::iter::once(effect).chain(self.open.get(effect).into_iter().flatten());
        let op = traits.find_map(|effect| self.symbols.op(effect, &last));
        let op = on_struct.or_else(|| op.cloned());
        let sig = op.as_ref().map(|op| FnSig {
            source: symbols::Source::Operation,
            handles: false,
            module: String::new(),
            owner: None,
            owner_ty: None,
            name: last.clone(),
            receiver: Receiver::Ref,
            effects: op.given.clone(),
            ret: None,
            full_ret: None,
            given: op.given.clone(),
            open: Open::new(),
            handler: true,
            trait_ref: None,
            is_provided: false,
        });
        self.args(&call.args, sig.as_ref());
        let needs_mut = op.as_ref().is_some_and(|op| op.takes_mut);
        self.require(effect, needs_mut, OPERATION, callee, line);
        self.use_effect(
            effect,
            Count {
                min: 1,
                max: Some(1),
            },
        );
        if let Some(step) = op.as_ref().and_then(|op| op.transition.as_ref()) {
            self.transition_state(effect, step, callee, line);
        }
        if let Some(op_name) = path.path.segments.last() {
            let owner = Spot::UpTo {
                start: path.path.span().byte_range().start,
                next: op_name.ident.span().byte_range().start,
            };
            let text = format!("{}.", self.capability(effect));
            self.edit(owner, text, effect, Some(callee));
        }
        if let Some(sig) = &sig {
            self.call_known(sig, callee, line, call.paren_token, args);
        }
        op.and_then(|op| op.ret)
    }

    /// A call of a function that the program does not define, or that makes a value.
    fn unknown_call(
        &mut self,
        call: &syn::ExprCall,
        names: &[Word],
        found: &[Found],
    ) -> Option<Ty> {
        let line = self.line(call.func.span());
        let callee = joined(names);
        let last = names.last().map_or("", Word::key);
        let mut given = self.args(&call.args, None);
        let is_io_fn = if let Some(method) = found.iter().find_map(|found| io_function(&found.path))
        {
            for (arg, ty) in call.args.iter().zip(&given) {
                self.use_io_method(arg, ty.as_ref(), method, &callee, line);
            }
            true
        } else {
            false
        };
        let is_mem_op =
            matches!(names, [.., of, _] if of == "mem") || matches!(last, "drop" | "forget");
        let is_io_wrapper_ctor = matches!(
            names,
            [.., ty, ctor]
                if matches!(ty.key(), "BufReader" | "BufWriter" | "LineWriter")
                    && matches!(ctor.key(), "new" | "with_capacity")
        );
        if let [.., of, name] = names
            && of == "mem"
            && let Some(Expr::Reference(from)) = call.args.first()
            && let Some(idx) = self.container_var(&from.expr)
        {
            let put = given.get(1).cloned().flatten();
            let is_empty = name != "replace" || call.args.get(1).is_some_and(makes_empty);
            if name == "take" || (name == "replace" && (is_empty || !self.is_linear(put.as_ref())))
            {
                self.take(Place::Var(idx));
            }
        }
        if matches!(last, "drop" | "forget") {
            for ty in &given {
                self.discard(ty.as_ref(), line);
            }
        }
        let variant = self.variant_named(found);
        let tuple_ty = self.type_named(found);
        if !is_io_fn && !is_mem_op && !is_io_wrapper_ctor && variant.is_none() && tuple_ty.is_none()
        {
            self.check_external_io_args(&call.args, &given, &callee, line);
        }
        if let [.., of, name] = names
            && of == "mem"
            && name == "take"
            && let Some(Expr::Reference(from)) = call.args.first()
        {
            self.take_default(&from.expr);
        }
        self.or_read_all(&mut given, &call.args);
        let given = given
            .into_iter()
            .enumerate()
            .map(|(idx, ty)| (Word::from_source(&idx.to_string()), ty));
        let given: Vec<(Word, Option<Ty>)> = given.collect();
        if let Some(variant) = variant {
            return Some(self.symbols.constructed_type(&variant, &given));
        }
        // `Name(..)` of a tuple struct. Its type arguments are not taken from arguments that hold a
        // linear value, as in [`types`].
        let holds_linear = given.iter().any(|(_, ty)| self.is_linear(ty.as_ref()));
        tuple_ty.map(|ty| {
            let of = ty.type_ref();
            let ty = match !holds_linear && self.symbols.is_struct(&of) {
                true => {
                    let owner = FieldsOf::of_struct(&of);
                    self.symbols.constructed_type(&owner, &given)
                }
                false => ty,
            };
            self.constructed(ty)
        })
    }

    /// The arguments of a call. A `with |..|` closure among them gets the callee's capabilities.
    pub(super) fn args(
        &mut self,
        args: &Punctuated<Expr, syn::Token![,]>,
        callee: Option<&FnSig>,
    ) -> Vec<Option<Ty>> {
        let called = callee.map(|sig| self.as_called(sig));
        // The effects the callee takes are ambiguous: the call is reported.
        let is_ambiguous = called.as_ref().is_some_and(Result::is_err);
        let capabilities = called.and_then(Result::ok).map(|(_, given)| given);
        args.iter()
            .map(|arg| match arg {
                Expr::Closure(closure) => {
                    self.closure(
                        closure,
                        ClosureHint {
                            param: None,
                            capabilities: capabilities.clone(),
                            is_ambiguous,
                        },
                    );
                    None
                }
                _ => {
                    let ty = self.value(arg, false);
                    // The effect of a borrowed capability was required at the borrow.
                    if !self.is_borrowed(arg.span()) {
                        self.pass_port(ty.as_ref(), self.line(arg.span()));
                    }
                    ty
                }
            })
            .collect()
    }

    /// Whether a capability was borrowed at this span.
    pub(super) fn is_borrowed(&self, span: Span) -> bool {
        (self.texts[self.text.number].edits).contains(Spot::tokens(span.byte_range()))
    }

    /// The type of a value constructed here, marked if it is a port struct.
    pub(super) fn constructed(&self, mut ty: Ty) -> Ty {
        let effect = self.symbols.effect_of(&ty.type_ref());
        ty.is_constructed = effect.is_some_and(|effect| self.symbols.is_port_struct(effect));
        ty
    }

    pub(super) fn method_call(&mut self, call: &syn::ExprMethodCall) -> Option<Ty> {
        let line = self.line(call.method.span());
        let name = Word::of(&call.method);
        let (ty, place) = self.place(&call.receiver);
        self.refill_receiver(call, ty.as_ref(), &name);
        if let Some(wrapped) = ty.as_ref().filter(|ty| ty.is_wrapper()) {
            return self.wrapper_call(call, name.key(), wrapped, place, line);
        }
        let symbols = self.symbols;
        let on = match &ty {
            Some(ty) => Some(ty.clone()),
            None => self
                .text
                .types
                .expr(&call.receiver)
                .filter(|on| self.determines_methods(on))
                .cloned(),
        };
        let container = on
            .as_ref()
            .filter(|on| is_container(on.std_key()) && !symbols.is_program_type(on));
        if let Some(on) = container
            && (symbols.is_linear(&on.clone().owned()) || is_inserting(name.key()))
            && matches!(symbols.method(Some(on), &name), Callee::Unknown)
        {
            return self.container_call(call, name.key(), on, place, line);
        }
        let local = on.as_ref().map(Ty::pointee).filter(|on| on.is_local());
        let of_body = local.map(|on| self.declared().members.callee(symbols, on, &name));
        let callee = match of_body {
            Some(Method::OfBody | Method::NotFound) => Callee::Unknown,
            Some(Method::Provided(callee)) => callee,
            Some(Method::Of(target)) => method_behind(symbols, Some(&target), &name),
            None if ty.is_none() => method_behind(symbols, on.as_ref(), &name),
            None => symbols.method(on.as_ref(), &name),
        };
        match callee {
            Callee::Known(sig) => {
                if sig.receiver == Receiver::Value {
                    self.take(place);
                }
                let mut sig = sig;
                if let Some(ty) = ty.as_ref().filter(|ty| ty.pointee().is_constructed)
                    && let Some(own) = symbols.effect_of(&ty.pointee().type_ref())
                {
                    sig.to_mut().effects.remove(own);
                }
                let sig = &*sig;
                self.args(&call.args, Some(sig));
                let args = ArgsEnd::of(&call.args);
                self.call_known(sig, name.written(), line, call.paren_token, args);
                if sig.receiver == Receiver::Ref {
                    self.discard_temporary(ty.as_ref(), place, line);
                }
                sig.ret.clone()
            }
            Callee::Ambiguous => {
                self.args(&call.args, None);
                self.ambiguous(name.written(), line);
                None
            }
            Callee::Std(effect) => {
                self.args(&call.args, None);
                self.call_std(&effect, name.written(), line);
                None
            }
            Callee::Unknown => {
                let given = self.args(&call.args, None);
                let is_known_std_receiver = on
                    .as_ref()
                    .is_some_and(|on| types::is_std(on.pointee().std_key()));
                if !is_known_std_receiver {
                    self.check_external_io_args(&call.args, &given, name.written(), line);
                }
                self.discard_temporary(ty.as_ref(), place, line);
                matches!(name.key(), "clone" | "to_owned")
                    .then(|| ty.map(|ty| self.type_of_clone(ty)))
                    .flatten()
            }
        }
    }

    /// The functions of the types that the text declares, and its scopes.
    pub(super) fn declared(&self) -> &Rc<Declared> {
        self.text.declared.get_or_init(|| {
            let code = self.text.code();
            let scopes = Scopes::new(self.symbols, self.module, code.text());
            let (members, braces) = Members::with_braces(&code.body.block, scopes);
            Rc::new(Declared {
                members: Rc::new(members),
                braces: Rc::new(braces),
            })
        })
    }

    /// Whether an inferred type determines the methods of a value: it is a type of the
    /// program, also one that a body declares, or a type of the standard library with known
    /// methods.
    fn determines_methods(&self, ty: &Ty) -> bool {
        let ty = ty.pointee();
        self.symbols.is_program_type(ty)
            || ty.refs().any(|of| self.symbols.effect_of(&of).is_some())
            || ty.is_local()
            || types::is_std(ty.std_key())
            || ty.is_tuple()
            || outside(ty).is_some()
    }

    /// The type of the clone of a value of `ty`.
    fn type_of_clone(&self, ty: Ty) -> Ty {
        match clone_copies_reference(self.symbols, &ty) {
            true => ty,
            false => ty.owned(),
        }
    }
}

impl ArgsEnd {
    fn of(args: &Punctuated<Expr, syn::Token![,]>) -> Self {
        if args.empty_or_trailing() {
            Self::Open
        } else {
            Self::Value
        }
    }
}
