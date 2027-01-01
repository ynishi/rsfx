//! What the `impl`s, the traits and the types of a body declare ([`Members`]). And for the check of
//! effects and linear values, the code of the macro calls that stay in an
//! [`ExpandedBody`](crate::domain::expanded_body::ExpandedBody) ([`CodeReader`]): it reads the tokens
//! of the code, and reports each name that refers to no variable to a [`NameVisitor`]. The other
//! rules read that code as a tree ([`names`](crate::domain::names)).
//!
//! What a name refers to is looked up by the position of its token:
//!
//! ```text
//! body --parse--> syntax tree --> infer_expanded --> BodyTypes: which names are variables, and the
//!                      |                             types of the receivers
//!                      +--------> Braces:            which `{` starts a block, a `mod` or an `impl`
//!                                                    --> Members: the functions of each type, and
//!                                                        the fields that its clone clones
//! call --> tokens --> CodeReader: at a `{`, enters its scope; at a name
//!                       a variable     --> nothing
//!                       a path         --> Scopes::resolve --> NameVisitor::path
//!                       a method       --> its receiver type --> NameVisitor::method
//!                       a macro call   --> the code that it generates, in the scopes of the call
//!                                          no macro of the program --> NameVisitor::unknown_macro
//! ```
//!
//! The code that a call generates is an [`Expansion`]: pieces, each a text of its own. At a call in
//! a piece, the piece of that call is read, in the scopes there. If a call cannot be expanded, all
//! the rules of its macro are read instead. Which text is read, and so which code a call in it
//! generates, is the [`CodeText`] of the scopes.
//!
//! The items that a call generates are read here in its code only. That they are in scope around
//! the call as well is up to [`Scopes`], and for their members to [`Members`].
//!
//! ## Variables in generated code
//!
//! A name of one segment refers to a variable if one of these holds:
//!
//! ```text
//! a token of the same `Origin` binds it, in the piece or around the call --> infer_generated
//! it is an argument, and certainly a variable around the call            --> Text::around
//! it is in the rules of a macro, and a variable where that is defined    --> Text::around
//! ```
//!
//! What the arguments themselves seem to bind is not enough: the macro may put the name that a
//! `let` or a `|..|` in them binds, and a name after it, into different blocks. Only if the
//! generated code cannot be parsed, a name that is certainly a variable among the arguments counts
//! as one.
//!
//! ## Arguments
//!
//! Of the arguments of a call, only what the generated code has counts. A name from them is reported
//! once:
//!
//! ```text
//! it refers in the generated code
//!   to the same as where the call is --> where the call is, and is marked here in UsedArgs
//!   to something else                --> in the generated code
//! it is not in the generated code    --> nowhere
//! ```
//!
//! It refers to something else if the macro declares an item or imports one, if it was taken for a
//! variable where the call is, or if the type of a receiver is known only in the generated code.
//! The name of an item that the call declares (`counter!(HITS)`) is no use of the item where the
//! call is: there, the generated code only declares it. If the call cannot be expanded, all of the
//! arguments count. What counts among the arguments of a call that is itself an argument, is up to
//! [`Counted`].
//!
//! The code of a macro that another macro generates from the arguments has a name from them as
//! well. Such a name has two origins, so it is reported in both places.
//!
//! ## Limit
//!
//! The same piece means something else in other scopes, or with other variables around it, and is
//! read again for each. If that is more than [`MAX_READ`] times for one call in a body, the call
//! counts as one that cannot be expanded.

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use proc_macro2::{Delimiter, Group, Ident, TokenStream, TokenTree};
use quote::ToTokens;
use syn::visit::{self, Visit};

use crate::domain::body::take_blocks;
use crate::domain::call_code::MAX_READ;
use crate::domain::expanded_body::{Root, start_of};
use crate::domain::generated_items::{
    CallPosition, CodeText, GeneratedItem, bang_of, generated_at, items_of,
};
use crate::domain::macros::{
    BodyCall, Called, CodeOfCall, DEFINITION_LEN, Definition, Expansion, MacroId, MacroKind,
    Origin, Piece, Source, TokenFrom, Written, call_before, ends_definitions, local_definition,
};
use crate::domain::name_tokens::{NameInTokens, NameKind, Next, args_after, next_at};
use crate::domain::scopes::{BlockItems, Namespace, Resolved, Scopes};
use crate::domain::symbols::{
    Callee, Fields, Found, Home, Symbols, Ty, idents_of, is_for_any_type, is_std, names_of,
    type_params,
};
use crate::domain::trait_impls::{derived_methods, derives_in, may_derive_clone};
use crate::domain::types::{
    BodyTypes, Certainty, GeneratedCode, NameUse, Passed, ReturnTypes, Variable, Within,
    infer_generated,
};
use crate::domain::used_args::{CallArgs, Counted, UsedArgs, start_of_path};

/// Receives the names that a [`CodeReader`] finds. Generated code may be read more than once, so
/// the same name may be reported again.
pub(crate) trait NameVisitor {
    /// A path that refers to no variable. `resolved` is what it is as a value in `scopes`.
    fn path(&mut self, path: &[String], resolved: Resolved, scopes: &Scopes<'_>);

    /// A method call. `ty` is the type of the receiver, if it was inferred.
    fn method(&mut self, name: &str, ty: Option<Ty>, members: &Members);

    /// A call of a macro that neither the body nor the program defines.
    fn unknown_macro(&mut self, path: &[String]);
}

/// What starts at a `{` of a body.
pub(crate) enum Brace {
    /// A block, or a `mod` in the body, with its items.
    Scope(BlockItems),
    /// The members of an `impl` or a trait, with the type that `Self` refers to in them.
    Members(Ty),
}

/// A type as written, by the segments of its path.
pub(crate) fn written(path: Vec<String>) -> Ty {
    let name = path.last().cloned().unwrap_or_default();
    Ty::named(&name).at(Home::Written(path))
}

/// The functions that the `impl`s and the traits of a body declare, and what a clone of a value of
/// each type of the body clones. The code of the functions is analyzed where it is written.
///
/// A method call on a value of a type of the body is resolved as in rustc:
///
/// ```text
/// Members::method(type, name)
///   1. the body declares it for the type  --> Method::OfBody
///   2. a trait of a module provides it    --> Method::Provided
///   3. the type derives it                --> Method::OfBody
///   4. the type implements `Deref`        --> its `Target`: again from 1 if it is a type of the
///                                             body, otherwise Method::Of
///   5. a macro may implement `Deref`      --> Method::Of, of a type that is not known
///   6. nothing of these                   --> Method::OfBody
/// ```
///
/// A macro may implement `Deref` for a type of the body if
///
/// - the type derives a trait that is not of the standard library, or an attribute of it names
///   `Deref`,
/// - a macro call in the body names `Deref`, in its arguments or in the rules that it leads to, or
/// - the body calls a macro that neither the program nor the standard library defines, in the place
///   of a statement or an item.
#[derive(Clone, Default)]
pub(crate) struct Members {
    /// The names of the functions of every `impl`, for a type of which it is not known which one of
    /// the body it is.
    pub(crate) names: BTreeSet<String>,
    /// What each type and each trait of the body has, by its [`Home::Body`], and what the body
    /// declares for a type of a module, by its [`Home::Own`].
    of: HashMap<Home, Declared>,
    /// What every type has: the `impl<T> Trait for T` of the body.
    of_any: Declared,
    /// Whether a macro call of the body may implement `Deref` for any of its types.
    may_deref: bool,
}

#[derive(Clone, Default)]
struct Declared {
    /// Each with whether it takes `self`: only then is it a method.
    functions: BTreeMap<String, bool>,
    /// The traits that the type implements, or the supertraits of the trait.
    traits: Vec<Ty>,
    /// What it dereferences to: several, if it depends on the type arguments or on `#[cfg(..)]`.
    targets: Vec<Parametric>,
    is_trait: bool,
    /// Whether the attributes of the type may give it an `impl Clone`, which clones each field.
    derives_clone: bool,
    /// The methods that the derive macros of the standard library give to it.
    derived: BTreeSet<&'static str>,
    /// Whether the attributes of the type may give it an `impl Deref`.
    may_deref: bool,
    /// Its fields, of all variants for an `enum`.
    fields: Vec<LocalField>,
}

/// A type that is written with the type parameters of another one: the `Target` of an
/// `impl Deref for ..`, or the type of a field.
#[derive(Clone)]
struct Parametric {
    /// Each type parameter in it is a [`Ty::param`].
    ty: Ty,
    /// The type arguments of the other type: the name of each that is a type parameter
    /// ([`Ty::param`]), and an empty text for another one.
    params: Vec<String>,
}

/// A field of a type of the body.
#[derive(Clone)]
struct LocalField {
    /// With its owner, as in `Name.field` and `Enum::Variant.0`.
    shown: String,
    ty: Parametric,
}

/// Which function a type of a body has by a name.
pub(crate) enum Member<T> {
    /// One that the body declares.
    InBody,
    /// What the modules provide.
    Provided(T),
    /// None that is known: the type may dereference to another one, for example.
    Unknown,
}

/// What a method call on a value of a type of a body refers to.
pub(crate) enum Method<T> {
    /// A method that the body declares, or none that is known, such as a derived one.
    OfBody,
    /// What the modules provide.
    Provided(T),
    /// A method of this type, which the type dereferences to and which is not declared in the body
    /// ([`Ty::unknown`]: it is not known which type it is).
    Of(Ty),
}

/// The maximum number of times that a value is dereferenced for one method call: the default
/// `recursion_limit` of rustc.
pub(crate) const MAX_DEREFS: usize = 128;

impl Members {
    /// Those of a whole body, whose function is in `scopes`.
    pub(crate) fn of_body(block: &syn::Block, mut scopes: Scopes<'_>) -> Self {
        let mut members = Self {
            may_deref: macros_may_deref(block, &scopes),
            ..Self::default()
        };
        Braces::new(&mut scopes, &mut members).visit_block(block);
        members
    }

    /// Adds what some code in `scopes` declares. Returns what each `{` in it means for names, by its
    /// position.
    pub(crate) fn add_code(
        &mut self,
        code: &Root<'_>,
        scopes: &mut Scopes<'_>,
    ) -> HashMap<usize, Brace> {
        let mut braces = Braces::new(scopes, self);
        match *code {
            Root::Block(block) => braces.visit_block(block),
            Root::Statements(stmts) => {
                braces.declare_statements(stmts);
                stmts.iter().for_each(|stmt| braces.visit_stmt(stmt));
            }
            Root::Value(value) => braces.visit_expr(value),
            Root::Type(ty) => braces.visit_type(ty),
            Root::Pattern(pat) => braces.visit_pat(pat),
            Root::Impl(items) => items.iter().for_each(|item| braces.visit_impl_item(item)),
            Root::Trait(items) => items.iter().for_each(|item| braces.visit_trait_item(item)),
            Root::Extern(items) => items
                .iter()
                .for_each(|item| braces.visit_foreign_item(item)),
            Root::Tokens(tokens) => braces.add_tokens(tokens.clone()),
        }
        braces.starts
    }

    /// The same for blocks.
    pub(crate) fn add_blocks(
        &mut self,
        blocks: &[syn::Block],
        scopes: &mut Scopes<'_>,
    ) -> HashMap<usize, Brace> {
        let mut braces = Braces::new(scopes, self);
        blocks.iter().for_each(|block| braces.visit_block(block));
        braces.starts
    }

    /// What the type or the trait of the body that is declared at `of` has by a name. If
    /// `takes_self`, only methods count. `provided` returns what the modules provide by the name for
    /// a type that implements these traits of theirs, or for a trait with these supertraits (then
    /// its second argument is true).
    pub(crate) fn find<T>(
        &self,
        of: &Home,
        name: &str,
        takes_self: bool,
        provided: impl FnOnce(&[Ty], bool) -> Option<T>,
    ) -> Member<T> {
        let is_trait = self.of.get(of).is_some_and(|own| own.is_trait);
        let Some(traits) = self.traits_outside(of, name, takes_self, is_trait) else {
            return Member::InBody;
        };
        provided(&traits, is_trait).map_or(Member::Unknown, Member::Provided)
    }

    /// The method `name` of a value of the type `ty` of the body. `provided` as in [`Self::find`].
    pub(crate) fn method<T>(
        &self,
        ty: &Ty,
        name: &str,
        provided: impl Fn(&[Ty], bool) -> Option<T>,
    ) -> Method<T> {
        let mut ty = ty.pointee().clone();
        for _ in 0..MAX_DEREFS {
            if !ty.is_local() {
                return Method::Of(ty);
            }
            // Such as `type Name<'a> = &'a Other;`.
            if !matches!(ty.home, Home::Body { .. }) {
                return Method::Of(Ty::unknown());
            }
            match self.find(&ty.home, name, true, &provided) {
                Member::InBody => return Method::OfBody,
                Member::Provided(provided) => return Method::Provided(provided),
                Member::Unknown => {}
            }
            let own = self.of.get(&ty.home);
            if own.is_some_and(|own| own.derived.contains(name)) {
                return Method::OfBody;
            }
            let Some(target) = self.target_of(&ty) else {
                // A trait has no `impl Deref` that its supertraits do not show.
                let may_deref = self.may_deref || own.is_some_and(|own| own.may_deref);
                let is_trait = own.is_some_and(|own| own.is_trait);
                return match may_deref && !is_trait {
                    true => Method::Of(Ty::unknown()),
                    false => Method::OfBody,
                };
            };
            ty = target.pointee().clone();
        }
        Method::Of(Ty::unknown())
    }

    /// [`Self::method`], where the modules provide what `symbols` has.
    pub(crate) fn callee<'s>(
        &self,
        symbols: &'s Symbols,
        ty: &Ty,
        name: &str,
    ) -> Method<Callee<'s>> {
        self.method(ty, name, |traits, is_trait| {
            symbols.method_of_traits(traits, is_trait, name)
        })
    }

    /// Whether an `impl` of the body declares a method `name` of the type at `of`, one of the body
    /// or of a module.
    pub(crate) fn declares_method(&self, of: &Home, name: &str) -> bool {
        let function = self.of.get(of).and_then(|own| own.functions.get(name));
        function.is_some_and(|is_method| *is_method)
    }

    /// What a derived clone of a value of this type of the body clones: each field, as shown in a
    /// message, with its type. Nothing if the type does not derive `Clone`.
    pub(crate) fn cloned_fields(&self, ty: &Ty) -> Vec<(String, Ty)> {
        let declared = self.of.get(&ty.home).filter(|own| own.derives_clone);
        let fields = declared.into_iter().flat_map(|own| &own.fields);
        fields
            .map(|field| (field.shown.clone(), field.ty.for_value(ty)))
            .collect()
    }

    /// Whether the attributes of this type of the body may give it an `impl Clone`.
    pub(crate) fn derives_clone(&self, ty: &Ty) -> bool {
        self.of.get(&ty.home).is_some_and(|own| own.derives_clone)
    }

    /// The type that a value of this type of the body dereferences to (`None`: it does not implement
    /// `Deref`).
    pub(crate) fn target_of(&self, ty: &Ty) -> Option<Ty> {
        match self.of.get(&ty.home)?.targets.as_slice() {
            [] => None,
            [target] => Some(target.for_value(ty)),
            _ => Some(Ty::unknown()),
        }
    }

    /// The traits of the modules that a type of the body implements, or that are supertraits of a
    /// trait of the body (`None`: the body declares a function `name` of the type or the trait).
    fn traits_outside(
        &self,
        of: &Home,
        name: &str,
        takes_self: bool,
        is_trait: bool,
    ) -> Option<Vec<Ty>> {
        let mut outside = Vec::new();
        let mut followed = HashSet::new();
        let first = self.of.get(of).into_iter().chain([&self.of_any]);
        let mut left: Vec<(&Declared, bool)> = first.map(|one| (one, true)).collect();
        while let Some((declared, is_first)) = left.pop() {
            let function = declared.functions.get(name);
            if function.is_some_and(|is_method| *is_method || !takes_self) {
                return None;
            }
            for one in &declared.traits {
                let Home::Body { .. } = &one.home else {
                    // A type has an `impl` of its own for each supertrait of its traits.
                    if is_first || is_trait {
                        outside.push(one.clone());
                    }
                    continue;
                };
                if followed.insert(&one.home) {
                    left.extend(self.of.get(&one.home).map(|declared| (declared, false)));
                }
            }
        }
        Some(outside)
    }
}

impl Declared {
    fn add_functions(&mut self, functions: BTreeMap<String, bool>) {
        for (name, is_method) in functions {
            *self.functions.entry(name).or_default() |= is_method;
        }
    }

    /// Adds a `Target`, unless it is there: the same `impl` may be read more than once.
    fn add_target(&mut self, target: Parametric) {
        if !self.targets.iter().any(|held| held.is_same(&target)) {
            self.targets.push(target);
        }
    }

    /// Adds a field, unless it is there: the same declaration may be read more than once.
    fn add_field(&mut self, field: LocalField) {
        let is_same = |held: &LocalField| held.shown == field.shown && held.ty.is_same(&field.ty);
        if !self.fields.iter().any(is_same) {
            self.fields.push(field);
        }
    }
}

impl Parametric {
    /// The `Target` of an `impl Deref for ..` with these members, as written. `of` is the type that
    /// it is for, as [`Scopes::owner_in_impl`] has it.
    fn target_of_impl(block: &syn::ItemImpl, members: &[&syn::ImplItem], of: &Ty) -> Self {
        let written = members.iter().find_map(|item| match item {
            syn::ImplItem::Type(item) if item.ident == "Target" => Some(Ty::full(&item.ty)),
            _ => None,
        });
        let written = written.unwrap_or_else(Ty::unknown);
        let args = of.args.iter();
        Self {
            ty: written.mark_params(&type_params(&block.generics)),
            params: args
                .map(|arg| match arg.param_name() {
                    Some(_) => arg.name.clone(),
                    None => String::new(),
                })
                .collect(),
        }
    }

    fn unknown() -> Self {
        Self {
            ty: Ty::unknown(),
            params: Vec::new(),
        }
    }

    /// The type that it is for a value of the type `of`. A type argument that is not known gives an
    /// unknown type.
    fn for_value(&self, of: &Ty) -> Ty {
        self.ty.clone().with_args(&self.params, &of.args, true)
    }

    fn is_same(&self, other: &Self) -> bool {
        self.params == other.params && is_same_type(&self.ty, &other.ty)
    }
}

/// The name of a function, with whether it takes `self`.
fn named_function(sig: &syn::Signature) -> (String, bool) {
    (sig.ident.to_string(), sig.receiver().is_some())
}

/// Whether the code that the macro calls of a body lead to may have an `impl Deref`
/// ([`Members`]).
fn macros_may_deref(block: &syn::Block, scopes: &Scopes<'_>) -> bool {
    let tokens = block.to_token_stream();
    let mut local = Vec::new();
    definitions_in(tokens.clone(), &mut local);
    let mut search = DerefSearch {
        symbols: scopes.symbols(),
        module: scopes.module(),
        local,
        read: BTreeSet::new(),
    };
    search.is_in(tokens, false, false)
}

/// Collects the `macro_rules!`s of a body, at any depth.
fn definitions_in(tokens: TokenStream, all: &mut Vec<Rc<Definition>>) {
    let tokens: Vec<TokenTree> = tokens.into_iter().collect();
    for (at, token) in tokens.iter().enumerate() {
        if let Some((name, rules)) = local_definition(&tokens[at..]) {
            all.push(Rc::new(Definition::in_body(name, &rules)));
        }
        if let TokenTree::Group(group) = token {
            definitions_in(group.stream(), all);
        }
    }
}

/// The search of [`macros_may_deref`].
struct DerefSearch<'a> {
    symbols: &'a Symbols,
    module: &'a str,
    /// The macros of the body.
    local: Vec<Rc<Definition>>,
    /// Those whose rules were searched.
    read: BTreeSet<MacroId>,
}

impl DerefSearch<'_> {
    /// Whether these tokens, or the rules that the calls among them lead to, may give an `impl
    /// Deref`. `of_macro`: they are arguments or rules of a macro. `is_code`: they are in a `{ .. }`,
    /// so the first of them starts a statement or an item.
    fn is_in(&mut self, tokens: TokenStream, of_macro: bool, is_code: bool) -> bool {
        let tokens: Vec<TokenTree> = tokens.into_iter().collect();
        let mut at = 0;
        while let Some(token) = tokens.get(at) {
            // The rules of a macro of the body count where it is called.
            if !of_macro && local_definition(&tokens[at..]).is_some() {
                at += DEFINITION_LEN;
                continue;
            }
            let is_found = match token {
                TokenTree::Ident(name) => of_macro && name == "Deref",
                TokenTree::Punct(p) if p.as_char() == '!' => self.is_in_call(&tokens, at, is_code),
                TokenTree::Group(group) => {
                    let is_call = at.checked_sub(1).is_some_and(|bang| {
                        is_punct(tokens.get(bang), '!') && call_before(&tokens, bang).is_some()
                    });
                    // `$(..)*` repeats what is in it.
                    let is_repeated = is_punct(before(&tokens, at), '$');
                    let is_code = group.delimiter() == Delimiter::Brace || (is_repeated && is_code);
                    self.is_in(group.stream(), of_macro || is_call, is_code)
                }
                _ => false,
            };
            if is_found {
                return true;
            }
            at += 1;
        }
        false
    }

    /// The same, for the rules of the macro of the call whose `!` is at `bang`.
    fn is_in_call(&mut self, tokens: &[TokenTree], bang: usize, is_code: bool) -> bool {
        let Some((path, args)) = call_before(tokens, bang) else {
            return false;
        };
        // The names, and `::` before each but the first.
        let mut start = bang - (3 * path.len() - 2);
        if is_punct(before(tokens, start), '$') {
            start -= 1;
            // `$name!(..)` calls a macro that an argument names.
            if path.first().is_none_or(|first| first != "crate") {
                return true;
            }
        }
        let call = BodyCall {
            path: &path,
            args: &args,
            module: self.module,
            local: &self.local,
        };
        // Which of the macros of the body of one name it is depends on the place of the call.
        let named = self.local.iter().filter(|one| path == [one.name()]);
        let mut called: Vec<Rc<Definition>> = named.cloned().collect();
        if called.is_empty() {
            called.extend(self.symbols.definition_of(&call));
        }
        if called.is_empty() {
            let is_known = matches!(
                self.symbols.kind_of_macro(&call),
                MacroKind::Standard | MacroKind::NotCode
            ) || path.last().is_some_and(|name| is_macro_of_std(name));
            return !is_known && starts_statement(tokens, start, is_code);
        }
        called.into_iter().any(|one| {
            self.read.insert(one.id().clone()) && self.is_in(one.plain.clone(), true, false)
        })
    }
}

fn before(tokens: &[TokenTree], at: usize) -> Option<&TokenTree> {
    at.checked_sub(1).and_then(|before| tokens.get(before))
}

/// Whether a statement or an item may start at this index. `is_code` as in [`DerefSearch::is_in`].
fn starts_statement(tokens: &[TokenTree], at: usize, is_code: bool) -> bool {
    match before(tokens, at) {
        None => is_code,
        Some(TokenTree::Punct(p)) => p.as_char() == ';',
        Some(TokenTree::Group(group)) => match group.delimiter() {
            Delimiter::Brace => true,
            // An attribute.
            Delimiter::Bracket => is_punct(before(tokens, at - 1), '#'),
            Delimiter::Parenthesis | Delimiter::None => false,
        },
        Some(TokenTree::Ident(_) | TokenTree::Literal(_)) => false,
    }
}

/// Whether it is the name of a macro of the standard library that generates no `impl`, other than
/// those whose [arguments are known](MacroKind::Standard).
fn is_macro_of_std(name: &str) -> bool {
    matches!(
        name,
        "asm"
            | "cfg"
            | "column"
            | "compile_error"
            | "concat"
            | "env"
            | "file"
            | "include_bytes"
            | "include_str"
            | "is_x86_feature_detected"
            | "line"
            | "module_path"
            | "option_env"
            | "thread_local"
    )
}

/// Reads the `{`s of a text that have a meaning for names, in its macro calls as well, and what the
/// types, the `impl`s and the traits in it, and in what its macro calls generate around them,
/// declare.
struct Braces<'s, 'a> {
    /// Keyed by the position of the `{`.
    starts: HashMap<usize, Brace>,
    /// The macro calls in the place of a member, by the position of their `!`.
    member_calls: HashMap<usize, CallPosition>,
    /// The scopes around the current place, in the text.
    scopes: &'s mut Scopes<'a>,
    members: &'s mut Members,
}

impl<'s, 'a> Braces<'s, 'a> {
    fn new(scopes: &'s mut Scopes<'a>, members: &'s mut Members) -> Self {
        Self {
            starts: HashMap::new(),
            member_calls: HashMap::new(),
            scopes,
            members,
        }
    }

    /// Adds the members of the types that a macro call declares around it.
    fn declare_generated(&mut self, call: &syn::Macro, position: CallPosition) {
        for (item, text) in generated_at(call, position, self.scopes.text()).items {
            if let GeneratedItem::Item(item) = item {
                let outer = self.scopes.in_text(text);
                self.declare(&item);
                self.scopes.in_text(outer);
            }
        }
    }

    /// Adds the members that an item declares: its `{`s are those of another text.
    fn declare(&mut self, item: &syn::Item) {
        match item {
            syn::Item::Struct(item) => self.declare_struct(item),
            syn::Item::Enum(item) => self.declare_enum(item),
            syn::Item::Union(item) => self.declare_union(item),
            syn::Item::Impl(item) => self.declare_impl(item),
            syn::Item::Trait(item) => self.declare_trait(item),
            syn::Item::Mod(syn::ItemMod {
                content: Some((_, items)),
                ..
            }) => {
                let inside = self.scopes.items_of_module(items);
                self.scopes.enter(&inside, 0);
                items.iter().for_each(|item| self.declare(item));
                self.scopes.leave();
            }
            syn::Item::Macro(item) => self.declare_generated(&item.mac, CallPosition::Module),
            _ => {}
        }
    }

    /// The members that the macro calls among those of an `impl` or a trait generate.
    fn generated_members<'t>(
        &self,
        calls: impl Iterator<Item = &'t syn::Macro>,
        position: CallPosition,
    ) -> Vec<GeneratedItem> {
        let text = self.scopes.text();
        let all = calls.flat_map(|call| generated_at(call, position, text).items);
        all.map(|(item, _)| item).collect()
    }

    fn declare_struct(&mut self, item: &syn::ItemStruct) {
        let fields = [(item.ident.to_string(), &item.fields)];
        self.add_type(&item.ident, &item.attrs, &item.generics, fields);
    }

    fn declare_enum(&mut self, item: &syn::ItemEnum) {
        let variants = item.variants.iter();
        let fields = variants.map(|one| (format!("{}::{}", item.ident, one.ident), &one.fields));
        self.add_type(&item.ident, &item.attrs, &item.generics, fields);
    }

    fn declare_union(&mut self, item: &syn::ItemUnion) {
        let fields = syn::Fields::Named(item.fields.clone());
        let fields = [(item.ident.to_string(), &fields)];
        self.add_type(&item.ident, &item.attrs, &item.generics, fields);
    }

    fn declare_impl(&mut self, item: &syn::ItemImpl) {
        let calls = item.items.iter().filter_map(|item| match item {
            syn::ImplItem::Macro(item) => Some(&item.mac),
            _ => None,
        });
        let generated = self.generated_members(calls, CallPosition::Impl);
        let generated = generated.iter().filter_map(|item| match item {
            GeneratedItem::Impl(item) => Some(item),
            _ => None,
        });
        let members: Vec<&syn::ImplItem> = item.items.iter().chain(generated).collect();
        let of_trait = item.trait_.as_ref().map(|(_, path, _)| self.resolved(path));
        let functions = members.iter().filter_map(|item| match item {
            syn::ImplItem::Fn(item) => Some(named_function(&item.sig)),
            _ => None,
        });
        let functions: BTreeMap<String, bool> = functions.collect();
        self.members.names.extend(functions.keys().cloned());
        let of = self.scopes.owner_in_impl(item, None);
        let deref = item.trait_.as_ref();
        let deref = deref.filter(|(_, path, _)| self.is_std_deref(path));
        let target = deref.map(|_| {
            let written = Parametric::target_of_impl(item, &members, &of);
            Parametric {
                ty: self.scopes.resolve_type(written.ty, Some(&of)),
                ..written
            }
        });
        let declared = if is_for_any_type(item) {
            Some(&mut self.members.of_any)
        } else if let Home::Body { .. } | Home::Own { .. } = of.home {
            Some(self.members.of.entry(of.home).or_default())
        } else {
            None
        };
        if let Some(declared) = declared {
            declared.add_functions(functions);
            declared.traits.extend(of_trait);
            if let Some(target) = target {
                declared.add_target(target);
            }
        }
    }

    fn declare_trait(&mut self, item: &syn::ItemTrait) {
        let calls = item.items.iter().filter_map(|item| match item {
            syn::TraitItem::Macro(item) => Some(&item.mac),
            _ => None,
        });
        let generated = self.generated_members(calls, CallPosition::Trait);
        let generated = generated.iter().filter_map(|item| match item {
            GeneratedItem::Trait(item) => Some(item),
            _ => None,
        });
        let supertraits = item.supertraits.iter().filter_map(|bound| match bound {
            syn::TypeParamBound::Trait(bound) => Some(self.resolved(&bound.path)),
            _ => None,
        });
        let supertraits: Vec<Ty> = supertraits.collect();
        let is_deref = item.supertraits.iter().any(|bound| match bound {
            syn::TypeParamBound::Trait(bound) => self.is_std_deref(&bound.path),
            _ => false,
        });
        let members = item.items.iter().chain(generated);
        let functions = members.filter_map(|item| match item {
            syn::TraitItem::Fn(item) => Some(named_function(&item.sig)),
            _ => None,
        });
        let of = self.scopes.owner_in_trait(item);
        let declared = self.members.of.entry(of.home).or_default();
        declared.is_trait = true;
        declared.add_functions(functions.collect());
        declared.traits.extend(supertraits);
        if is_deref {
            declared.add_target(Parametric::unknown());
        }
    }

    fn add_member_call(&mut self, call: &syn::Macro, position: CallPosition) {
        self.member_calls.insert(bang_of(call), position);
    }

    /// The trait that a path names.
    fn resolved(&self, path: &syn::Path) -> Ty {
        let of_trait = self.scopes.resolve_type(written(names_of(path)), None);
        of_trait.or_of_prelude()
    }

    /// Whether a path of a trait names `Deref` of the standard library.
    fn is_std_deref(&self, path: &syn::Path) -> bool {
        let resolved = self.scopes.resolve(&names_of(path), Namespace::Type);
        let (found, _) = resolved.parts();
        let is_deref = |one: &Found| match one.path.as_slice() {
            [root, module, name] => is_std(root) && module == "ops" && name == "Deref",
            _ => false,
        };
        // A trait of the module shadows what a `use ..::*` imports.
        found.iter().any(is_deref) && !matches!(self.resolved(path).home, Home::Own { .. })
    }

    fn add(&mut self, at: syn::token::Brace, brace: Brace) {
        let at = at.span.open().byte_range().start;
        self.starts.insert(at, brace);
    }

    /// Records the fields of a type that is declared here, each list with the text that names its
    /// owner in a message.
    fn add_type<'f>(
        &mut self,
        name: &Ident,
        attrs: &[syn::Attribute],
        generics: &syn::Generics,
        fields: impl IntoIterator<Item = (String, &'f syn::Fields)>,
    ) {
        let params = type_params(generics);
        let mut of = written(vec![name.to_string()]);
        of.args = params.iter().map(|param| Ty::param(param)).collect();
        let names: Vec<String> = of.args.iter().map(|param| param.name.clone()).collect();
        // What `Self` refers to in the fields.
        let of = self.scopes.resolve_type(of, None);
        let found = |names: &[String]| self.scopes.resolve(names, Namespace::Type).parts().0;
        let derives_clone = may_derive_clone(attrs, &found);
        let derives = attrs.iter().flat_map(|attr| derives_in(&attr.meta));
        let derives: Vec<_> = derives
            .map(|path| path.last().and_then(|name| derived_methods(name)))
            .collect();
        let names_deref = |attr: &syn::Attribute| {
            let mut names = Vec::new();
            idents_of(attr.meta.to_token_stream(), &mut names);
            names.iter().any(|name| name == "Deref")
        };
        let may_deref = derives.contains(&None) || attrs.iter().any(names_deref);
        let mut all = Vec::new();
        for (owner, fields) in fields {
            for (name, field) in Fields::of(fields).names.iter().zip(fields) {
                let ty = Ty::full(&field.ty).mark_params(&params);
                all.push(LocalField {
                    shown: format!("{owner}.{name}"),
                    ty: Parametric {
                        ty: self.scopes.resolve_type(ty, Some(&of)),
                        params: names.clone(),
                    },
                });
            }
        }
        let declared = self.members.of.entry(of.home).or_default();
        declared.derives_clone |= derives_clone;
        declared.may_deref |= may_deref;
        let derived = derives.into_iter().flatten().flatten();
        declared.derived.extend(derived.copied());
        for field in all {
            declared.add_field(field);
        }
    }

    /// Adds the members of the types that the macro calls among some statements declare around them.
    fn declare_statements(&mut self, stmts: &[syn::Stmt]) {
        for stmt in stmts {
            if let syn::Stmt::Macro(call) = stmt {
                self.declare_generated(&call.mac, CallPosition::Statement);
            }
        }
    }

    /// Adds those among the tokens of a macro.
    fn add_tokens(&mut self, tokens: TokenStream) {
        let mut blocks = Vec::new();
        take_blocks(tokens, &mut blocks);
        for block in &blocks {
            self.visit_block(block);
        }
    }
}

impl<'ast> Visit<'ast> for Braces<'_, '_> {
    fn visit_block(&mut self, block: &'ast syn::Block) {
        let items = self.scopes.items_of_block(block);
        self.scopes.enter(&items, 0);
        self.add(block.brace_token, Brace::Scope(items));
        self.declare_statements(&block.stmts);
        visit::visit_block(self, block);
        self.scopes.leave();
    }

    fn visit_item_mod(&mut self, item: &'ast syn::ItemMod) {
        let Some((brace, items)) = &item.content else {
            return;
        };
        let inside = self.scopes.items_of_module(items);
        self.scopes.enter(&inside, 0);
        self.add(*brace, Brace::Scope(inside));
        for item in items {
            if let syn::Item::Macro(call) = item {
                self.declare_generated(&call.mac, CallPosition::Module);
            }
        }
        visit::visit_item_mod(self, item);
        self.scopes.leave();
    }

    fn visit_item_struct(&mut self, item: &'ast syn::ItemStruct) {
        self.declare_struct(item);
        visit::visit_item_struct(self, item);
    }

    fn visit_item_enum(&mut self, item: &'ast syn::ItemEnum) {
        self.declare_enum(item);
        visit::visit_item_enum(self, item);
    }

    fn visit_item_union(&mut self, item: &'ast syn::ItemUnion) {
        self.declare_union(item);
        visit::visit_item_union(self, item);
    }

    fn visit_item_impl(&mut self, item: &'ast syn::ItemImpl) {
        let of = self.scopes.owner_in_impl(item, None);
        self.add(item.brace_token, Brace::Members(of));
        self.declare_impl(item);
        visit::visit_item_impl(self, item);
    }

    fn visit_item_trait(&mut self, item: &'ast syn::ItemTrait) {
        let of = self.scopes.owner_in_trait(item);
        self.add(item.brace_token, Brace::Members(of));
        self.declare_trait(item);
        visit::visit_item_trait(self, item);
    }

    fn visit_impl_item_macro(&mut self, item: &'ast syn::ImplItemMacro) {
        self.add_member_call(&item.mac, CallPosition::Impl);
        visit::visit_impl_item_macro(self, item);
    }

    fn visit_trait_item_macro(&mut self, item: &'ast syn::TraitItemMacro) {
        self.add_member_call(&item.mac, CallPosition::Trait);
        visit::visit_trait_item_macro(self, item);
    }

    fn visit_foreign_item_macro(&mut self, item: &'ast syn::ForeignItemMacro) {
        self.add_member_call(&item.mac, CallPosition::Extern);
        visit::visit_foreign_item_macro(self, item);
    }

    fn visit_macro(&mut self, call: &'ast syn::Macro) {
        self.add_tokens(call.tokens.clone());
    }
}

/// What is known of the text whose tokens are read. The positions are those of this text.
struct Text {
    /// Tells it from the other texts of this [`CodeReader`].
    id: usize,
    code: CodeText,
    types: Rc<BodyTypes>,
    /// For the code of a macro: the names that refer to a variable where they are written, as an
    /// argument or in the rules of a macro of the body.
    around: BTreeMap<usize, Certainty>,
    braces: HashMap<usize, Brace>,
    /// [`Braces::member_calls`]
    member_calls: HashMap<usize, CallPosition>,
}

/// The syntax tree of a text.
enum Syntax<'t> {
    /// The whole text as one block, or the blocks in it.
    Blocks(&'t [syn::Block]),
    /// The code of a macro call in the place of a member.
    Members(Vec<GeneratedItem>),
    /// Of the text, only this macro call is read.
    Call(&'t syn::Macro, Option<CallPosition>),
}

impl Text {
    /// How certain it is that a name of one segment refers to a variable, or is no reference to an
    /// item (`None`: it refers to an item).
    fn variable(&self, at: usize) -> Option<Certainty> {
        let known = self.types.names.get(&at).map(|name| name.certainty());
        known.or_else(|| self.around.get(&at).copied())
    }

    fn is_variable(&self, at: usize, is_called: bool) -> bool {
        let certainty = self.variable(at);
        certainty.is_some_and(|certainty| certainty.is_variable(is_called))
    }

    /// Whether the name at this position, among the arguments of a call, refers to a variable
    /// wherever `piece` has it. `given` are the variables around the call that the arguments name.
    fn is_variable_for(&self, piece: &Piece, at: usize, given: Option<&Passed>) -> bool {
        if self.around.contains_key(&at) {
            return true;
        }
        let is_certain = self.types.names.get(&at) == Some(&NameUse::Variable(Certainty::Certain));
        let is_around = || given.is_some_and(|given| given.contains_key(&at));
        // If the piece can be parsed, it shows what binds the other names.
        is_certain && (is_around() || piece.block().is_none())
    }

    /// Where the token at this position is written (`None`: it is not in a source text).
    fn written(&self, at: usize) -> Option<Written> {
        match &self.code {
            CodeText::Body(_) => Some(Written::at_call_site(at)),
            CodeText::Piece {
                expansion, number, ..
            } => {
                let token = expansion.piece(*number).tokens.get(&at);
                token.map(|token| token.written.clone())
            }
            CodeText::Rules(definition) => definition.written(at, 0),
        }
    }
}

/// What is read among the arguments of a call in a body where the call is, by the position of the
/// first token.
#[derive(Default)]
struct ReadArgs {
    paths: BTreeMap<usize, ReadPath>,
    methods: BTreeSet<usize>,
    calls: BTreeMap<usize, ReadCall>,
}

struct ReadPath {
    path: Vec<String>,
    /// As in [`NameKind::Path`].
    is_called: bool,
    may_call: bool,
}

/// A macro call among the arguments.
struct ReadCall {
    path: Vec<String>,
    /// The position of its `!`.
    bang: usize,
}

impl ReadArgs {
    fn add(&mut self, tokens: TokenStream) {
        let tokens: Vec<TokenTree> = tokens.into_iter().collect();
        let mut at = 0;
        while at < tokens.len() {
            at = match next_at(&tokens, at) {
                Next::Definition(..) => at + DEFINITION_LEN,
                Next::Group(group) => {
                    self.add(group.stream());
                    at + 1
                }
                Next::Skipped(end) => end,
                Next::Name(NameInTokens { path, end, kind }) => {
                    let place = start_of(&tokens[at]);
                    match kind {
                        NameKind::Method => {
                            self.methods.insert(place);
                        }
                        NameKind::Macro => {
                            let bang = tokens.get(end).map_or(place, start_of);
                            self.calls.insert(place, ReadCall { path, bang });
                        }
                        NameKind::Path {
                            is_called,
                            may_call,
                        } => {
                            let read = ReadPath {
                                path,
                                is_called,
                                may_call,
                            };
                            self.paths.insert(place, read);
                        }
                        NameKind::Other => {}
                    }
                    end
                }
            };
        }
    }
}

/// Some tokens of generated code that are written among the arguments of the call in the body.
struct InArgs<'r> {
    /// The position of the first one in the body.
    at: usize,
    call: &'r CallSite,
    /// Whether they are from the arguments directly, and not from the rules of a macro that the
    /// generated code defines.
    is_direct: bool,
}

/// The call in a body that leads to the code of a macro.
#[derive(Clone)]
struct CallSite {
    body: Rc<Text>,
    args: Rc<ReadArgs>,
    /// The innermost call that is written in the body.
    place: (usize, usize),
    /// The position of the `!` of the call in the body whose expansion is read.
    bang: usize,
}

/// What is known around the function bodies of a check.
#[derive(Clone, Copy)]
pub(crate) struct Environment<'a> {
    pub(crate) symbols: &'a Symbols,
    pub(crate) module: &'a str,
    pub(crate) returns: &'a dyn ReturnTypes,
    /// What the body declares that the code to read is a part of (empty: the code is a whole body).
    pub(crate) members: &'a Members,
}

/// A place in which a macro is defined.
#[derive(Clone, Default)]
struct DefinedIn {
    /// `None`: a module.
    text: Option<Rc<Text>>,
    owner: Option<Ty>,
    bounds: HashMap<String, Ty>,
}

impl DefinedIn {
    /// The variables around a macro that its rules name, by their position in the defining text.
    fn variables(&self, definition: &Definition) -> Option<&Passed> {
        self.text.as_ref()?.types.given.get(&definition.name_at?)
    }
}

/// Where the macros in scope are defined.
#[derive(Default)]
struct Definitions {
    /// The place of a macro of the body that is not in `all`: its text, if a call is being read.
    body: DefinedIn,
    all: BTreeMap<MacroId, DefinedIn>,
}

impl Definitions {
    fn of(&self, definition: &Definition) -> DefinedIn {
        let known = self.all.get(definition.id()).cloned();
        known.unwrap_or_else(|| match definition.id() {
            MacroId::Body(_) => self.body.clone(),
            MacroId::Program(_) | MacroId::Generated(_) => DefinedIn::default(),
        })
    }
}

/// The maximum depth of the calls in generated code whose type is inferred to know that of the
/// code around them.
const MAX_TYPED_DEPTH: usize = 8;

/// The maximum number of pieces that are read for such types for one call in a body.
const MAX_TYPED: usize = 256;

/// The types in a piece, and that of its value.
#[derive(Default)]
struct Inferred {
    types: Rc<BodyTypes>,
    ty: Option<Ty>,
}

/// The types in the pieces of an expansion, as far as they were inferred.
#[derive(Default)]
struct TypeCache {
    known: RefCell<Vec<KnownTypes>>,
    depth: Cell<usize>,
    count: Cell<usize>,
    /// Whether the type of a call was not inferred because of a limit.
    is_cut: Cell<bool>,
}

struct KnownTypes {
    piece: usize,
    /// The [scopes](Scopes::marks) and the variables around the call.
    marks: Vec<usize>,
    variables: String,
    inferred: Rc<Inferred>,
    /// The marks are the addresses of these scopes.
    _scopes: Vec<BlockItems>,
}

/// Infers the types in the pieces of an expansion.
struct PieceTypes<'r> {
    environment: Environment<'r>,
    /// The position of the `!` of the call in the body.
    call: usize,
    expansion: &'r Rc<Expansion>,
    definitions: &'r Definitions,
    cache: &'r TypeCache,
}

impl PieceTypes<'_> {
    /// The types in the piece of this number, called in `scopes` with these variables around it.
    fn of(&self, number: usize, scopes: &Scopes<'_>, variables: Vec<Variable>) -> Rc<Inferred> {
        let marks = scopes.marks();
        let shown = format!("{variables:?}");
        let is_known =
            |one: &&KnownTypes| one.piece == number && one.marks == marks && one.variables == shown;
        if let Some(known) = self.cache.known.borrow().iter().find(is_known) {
            return Rc::clone(&known.inferred);
        }
        let piece = self.expansion.piece(number);
        // Which variables there are is not known in code that cannot be parsed.
        let Some(block) = piece.block() else {
            return Rc::default();
        };
        let defined = self.definitions.of(&piece.definition);
        let was_cut = self.cache.is_cut.replace(false);
        self.cache.count.update(|count| count + 1);
        self.cache.depth.update(|depth| depth + 1);
        let within = InPiece { types: self, piece };
        let around = scopes.items();
        let mut scopes = scopes.clone();
        scopes.in_text(CodeText::Piece {
            call: self.call,
            expansion: Rc::clone(self.expansion),
            number,
        });
        let code = GeneratedCode {
            block,
            module: self.environment.module,
            owner: defined.owner,
            bounds: defined.bounds,
            scopes,
            variables,
            within: &within,
        };
        let symbols = self.environment.symbols;
        let (types, ty) = infer_generated(code, symbols, self.environment.returns);
        self.cache.depth.update(|depth| depth - 1);
        let inferred = Rc::new(Inferred {
            types: Rc::new(types),
            ty,
        });
        let is_cut = self.cache.is_cut.get();
        self.cache.is_cut.set(is_cut || was_cut);
        if !is_cut {
            self.cache.known.borrow_mut().push(KnownTypes {
                piece: number,
                marks,
                variables: shown,
                inferred: Rc::clone(&inferred),
                _scopes: around,
            });
        }
        inferred
    }

    /// The variables around a call that the code of its piece may name. `args` are the positions
    /// of the arguments in the text with the call, and `passed` the variables that they name.
    fn variables(&self, piece: &Piece, args: &[usize], passed: Option<&Passed>) -> Vec<Variable> {
        let defined = self.definitions.of(&piece.definition);
        let of_definition = defined.variables(&piece.definition);
        let mut all: BTreeMap<(String, Origin), Variable> = BTreeMap::new();
        for token in piece.tokens.values() {
            let variable = match token.from {
                TokenFrom::Args(number) => {
                    let there = args.get(number);
                    passed.zip(there).and_then(|(passed, at)| passed.get(at))
                }
                TokenFrom::Rules(at) => {
                    let there = piece.definition.defined_at(at);
                    let there = of_definition.zip(there);
                    there.and_then(|(passed, at)| passed.get(&at))
                }
            };
            if let Some(variable) = variable {
                let origin = token.written.origin.clone();
                let key = (variable.name.clone(), origin.clone());
                all.entry(key).or_insert_with(|| Variable {
                    origin,
                    ..variable.clone()
                });
            }
        }
        all.into_values().collect()
    }
}

/// The tokens of a piece whose types are inferred.
struct InPiece<'r> {
    types: &'r PieceTypes<'r>,
    piece: &'r Piece,
}

impl<'r> Within<'r> for InPiece<'r> {
    fn written(&self, at: usize) -> Option<Written> {
        let token = self.piece.tokens.get(&at);
        token.map(|token| token.written.clone())
    }

    fn type_of_call(&self, bang: usize, passed: &Passed, scopes: &Scopes<'r>) -> Option<Ty> {
        let Some(Called::Piece { number, args, .. }) = self.piece.called(bang) else {
            return None;
        };
        let cache = self.types.cache;
        if cache.depth.get() >= MAX_TYPED_DEPTH || cache.count.get() >= MAX_TYPED {
            cache.is_cut.set(true);
            return None;
        }
        let piece = self.types.expansion.piece(*number);
        let variables = self.types.variables(piece, args, Some(passed));
        self.types.of(*number, scopes, variables).ty.clone()
    }
}

/// The code of a macro, as [`CodeRead`] has it.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum Unit {
    Piece(usize),
    /// With the scopes around the call that are themselves in the rules of macros.
    Rules(MacroId, Vec<ScopeInRules>),
}

/// A scope in the rules of a macro: the macro, and the position of its `{` there. Each time that the
/// rules are read, it declares the same.
type ScopeInRules = (MacroId, usize);

/// Some code of macros that was read: the [scopes](Scopes::marks) in which it was, the call in the
/// body, and the variables around it.
type UnitRead = (Unit, Vec<usize>, (usize, usize), String);

/// The code of macros that was read for the current call in the body.
#[derive(Default)]
struct CodeRead {
    all: BTreeSet<UnitRead>,
    /// Whether a piece was not read because of the limit.
    is_cut: bool,
}

/// Reads the code of a macro call that stays in a body, or its arguments, as tokens.
pub(crate) struct CodeReader<'a, V> {
    environment: Environment<'a>,
    /// The type that `Self` refers to, where the code is written: none in the rules of a macro of a
    /// module.
    owner: Option<Ty>,
    /// The scopes of the body around the current token.
    scopes: Scopes<'a>,
    /// For each of the scopes, whether the code of a macro has it, and not the body.
    generated: Vec<bool>,
    bounds: HashMap<String, Ty>,
    members: Members,
    text: Rc<Text>,
    /// The number of ids given to a [`Text`].
    ids: usize,
    /// The macros in scope that are none of the program. The last one of a name shadows the others.
    local: Vec<Rc<Definition>>,
    /// Which code of the body counts at the current token.
    counted: Counted,
    /// The calls in the body whose arguments are read, by the position of their `!`.
    args_of: Vec<usize>,
    definitions: Definitions,
    /// The call in the body, if the tokens are the code of a macro.
    call: Option<CallSite>,
    /// What the code read for it has of its arguments.
    used: UsedArgs,
    /// The tokens of its arguments that were read as code: the text, and the position in it. A text
    /// may also have some that only another macro gets.
    read_as_code: BTreeSet<(usize, usize)>,
    code_read: CodeRead,
    /// The numbers of the pieces around the current token.
    open: Vec<usize>,
    /// The scopes around the current token that are in the rules of macros, which are the innermost
    /// ones: `None` for one that declares nothing.
    in_rules: Vec<Option<ScopeInRules>>,
    /// The macros around the current token all of whose rules are read.
    open_rules: Vec<MacroId>,
    /// The texts read for it: their scopes are told apart by their address.
    kept: Vec<Rc<Text>>,
    types: TypeCache,
    visitor: V,
}

impl<'a, V: NameVisitor> CodeReader<'a, V> {
    /// A reader of code in `scopes`, where `Self` refers to `owner`.
    pub(crate) fn new(
        environment: Environment<'a>,
        owner: Option<Ty>,
        bounds: HashMap<String, Ty>,
        scopes: Scopes<'a>,
        visitor: V,
    ) -> Self {
        let body = DefinedIn {
            text: None,
            owner: owner.clone(),
            bounds: bounds.clone(),
        };
        Self {
            environment,
            owner,
            generated: vec![false; scopes.depth()],
            bounds,
            members: environment.members.clone(),
            text: Rc::new(Text {
                id: 0,
                code: scopes.text().clone(),
                types: Rc::default(),
                around: BTreeMap::new(),
                braces: HashMap::new(),
                member_calls: HashMap::new(),
            }),
            scopes,
            ids: 0,
            local: Vec::new(),
            counted: Counted::All,
            args_of: Vec::new(),
            definitions: Definitions {
                body,
                all: BTreeMap::new(),
            },
            call: None,
            used: UsedArgs::default(),
            read_as_code: BTreeSet::new(),
            code_read: CodeRead::default(),
            open: Vec::new(),
            in_rules: Vec::new(),
            open_rules: Vec::new(),
            kept: Vec::new(),
            types: TypeCache::default(),
            visitor,
        }
    }

    /// Reads what counts of the arguments of a macro call in the body. `blocks` are the blocks in
    /// them, and `types` those of the whole body.
    pub(crate) fn args(
        &mut self,
        call: &syn::Macro,
        counted: Counted,
        blocks: &[syn::Block],
        types: Rc<BodyTypes>,
    ) {
        self.counted = counted;
        self.args_of.push(bang_of(call));
        // The types of another text have nothing to do with those of this one.
        self.members = self.environment.members.clone();
        let code = self.scopes.text().clone();
        let syntax = Syntax::Blocks(blocks);
        self.text = Rc::new(self.new_text(code, types, BTreeMap::new(), &syntax));
        self.tokens(call.tokens.clone());
        self.args_of.pop();
    }

    /// Reads the code that a macro call in a body leads to, without its arguments. `types` are those
    /// of the body, `counted` is what counts around the call, and `position` is `None` for a call
    /// that is an expression.
    pub(crate) fn call(
        &mut self,
        call: &syn::Macro,
        counted: Counted,
        position: Option<CallPosition>,
        types: Rc<BodyTypes>,
    ) -> CallArgs {
        self.counted = counted;
        let code = self.scopes.text().clone();
        let syntax = Syntax::Call(call, position);
        self.text = Rc::new(self.new_text(code, types, BTreeMap::new(), &syntax));
        self.outermost_call(&MacroCall {
            path: &names_of(&call.path),
            args: call.tokens.clone(),
            at: start_of_path(None, &call.path),
            bang: bang_of(call),
        })
    }

    /// Returns the visitor, with what it has gathered.
    pub(crate) fn finish(self) -> V {
        self.visitor
    }

    fn new_text(
        &mut self,
        code: CodeText,
        types: Rc<BodyTypes>,
        around: BTreeMap<usize, Certainty>,
        syntax: &Syntax<'_>,
    ) -> Text {
        self.ids += 1;
        let outer = self.scopes.in_text(code.clone());
        let mut braces = Braces::new(&mut self.scopes, &mut self.members);
        match syntax {
            Syntax::Blocks(blocks) => blocks.iter().for_each(|block| braces.visit_block(block)),
            Syntax::Members(members) => {
                for member in members {
                    match member {
                        GeneratedItem::Item(item) => braces.visit_item(item),
                        GeneratedItem::Impl(item) => braces.visit_impl_item(item),
                        GeneratedItem::Trait(item) => braces.visit_trait_item(item),
                        GeneratedItem::Extern(item) => braces.visit_foreign_item(item),
                    }
                }
            }
            Syntax::Call(call, Some(position)) => braces.add_member_call(call, *position),
            Syntax::Call(_, None) => {}
        }
        let Braces {
            starts,
            member_calls,
            ..
        } = braces;
        self.scopes.in_text(outer);
        Text {
            id: self.ids,
            code,
            types,
            around,
            braces: starts,
            member_calls,
        }
    }

    fn tokens(&mut self, tokens: TokenStream) {
        let tokens: Vec<TokenTree> = tokens.into_iter().collect();
        let mut at = 0;
        while at < tokens.len() {
            let next = next_at(&tokens, at);
            self.use_tokens(&tokens[at..next.end(at)]);
            at = match next {
                Next::Definition(name, rules) => {
                    self.define(name, rules);
                    at + DEFINITION_LEN
                }
                Next::Group(group) => {
                    let macros = self.local.len();
                    self.group(group);
                    if ends_definitions(&tokens, at) {
                        self.local.truncate(macros);
                    }
                    at + 1
                }
                Next::Skipped(end) => end,
                Next::Name(name) => self.name(&tokens, at, &name),
            };
        }
    }

    /// Reads the tokens of a group, in the scope that starts at its `{`.
    fn group(&mut self, group: &Group) {
        let at = group.span_open().byte_range().start;
        let text = Rc::clone(&self.text);
        let brace = text.braces.get(&at);
        match brace.filter(|_| group.delimiter() == Delimiter::Brace) {
            None => self.tokens(group.stream()),
            Some(Brace::Scope(items)) => {
                let written = text.written(at);
                let is_of_body = written.is_some_and(|written| written.origin.is_call_site());
                self.scopes.enter(items, 0);
                self.generated.push(!is_of_body);
                if let CodeText::Rules(definition) = &text.code {
                    let scope = (definition.id().clone(), at);
                    self.in_rules.push((!items.is_empty()).then_some(scope));
                    self.tokens(group.stream());
                    self.in_rules.pop();
                } else {
                    self.tokens(group.stream());
                }
                self.generated.pop();
                self.scopes.leave();
            }
            Some(Brace::Members(of)) => {
                let outer = self.owner.replace(of.clone());
                self.tokens(group.stream());
                self.owner = outer;
            }
        }
    }

    /// Reads a name at the index `at`. Returns the index at which to continue.
    fn name(&mut self, tokens: &[TokenTree], at: usize, name: &NameInTokens) -> usize {
        let NameInTokens { path, end, kind } = name;
        let place = start_of(&tokens[at]);
        // The marks of a name are for the text of the body.
        let is_absent = matches!(self.text.code, CodeText::Body(_)) && !self.counted.item(place);
        match kind {
            NameKind::Other => {}
            NameKind::Macro => return self.macro_call(tokens, at, name),
            _ if is_absent => {}
            NameKind::Method => {
                let ty = self.text.types.receivers.get(&place).cloned();
                if let Some(last) = path.last()
                    && !self.uses_method_of_args(tokens, at, ty.as_ref())
                {
                    self.visitor.method(last, ty, &self.members);
                }
            }
            NameKind::Path {
                is_called,
                may_call,
            } => {
                if path.len() == 1 && self.text.is_variable(place, *is_called) {
                    self.use_variable_of_args(place);
                    return *end;
                }
                let is_read = self.uses_path_of_args(&tokens[at..*end], path, *may_call);
                if is_read || self.is_declared_from_args(path) {
                    return *end;
                }
                let resolved = self.scopes.resolve(path, Namespace::Value);
                self.visitor.path(path, resolved, &self.scopes);
            }
        }
        *end
    }

    /// Where these tokens are written, if all of them are in the text of the body. Only the marks of
    /// those among the arguments of the call are looked up.
    fn in_args(&self, tokens: &[TokenTree]) -> Option<InArgs<'_>> {
        let call = self.call.as_ref()?;
        let position = |token: &TokenTree| {
            let written = self.text.written(start_of(token))?;
            match written.source() {
                Source::Body(at) => Some((at, written.origin.is_call_site())),
                Source::Rules { .. } => None,
            }
        };
        let all: Option<Vec<(usize, bool)>> = tokens.iter().map(position).collect();
        let all = all?;
        Some(InArgs {
            at: all.first()?.0,
            call,
            is_direct: all.iter().all(|(_, is_direct)| *is_direct),
        })
    }

    /// Marks these tokens of generated code as far as they are written in the body.
    fn use_tokens(&mut self, tokens: &[TokenTree]) {
        if self.call.is_none() {
            return;
        }
        for token in tokens {
            let place = start_of(token);
            let written = self.text.written(place);
            if let Some(Source::Body(at)) = written.map(|written| written.source()) {
                self.used.add_token(at);
                self.read_as_code.insert((self.text.id, place));
            }
        }
    }

    /// Marks a name in generated code that refers to a variable, if it is an argument that refers
    /// to the same variable where the call is.
    fn use_variable_of_args(&mut self, place: usize) {
        let Some(call) = &self.call else {
            return;
        };
        let written = self.text.written(place);
        let Some(Source::Body(at)) = written.map(|written| written.source()) else {
            return;
        };
        let types = &self.text.types;
        let is_same = match types.bindings.get(&place) {
            Some(here) => call.body.types.bindings.get(&at) == Some(here),
            // In code that cannot be parsed, nothing shows that it is another one.
            None => !types.names.contains_key(&place),
        };
        if is_same {
            self.used.add_variable(at);
        } else if let Some(NameUse::Variable(_)) = types.names.get(&place) {
            // The name in a pattern, which binds a variable, refers to none.
            self.used.add_other_variable(at);
        }
    }

    /// Whether a path in generated code is read where the call in the body is, and not here: it is
    /// an argument that refers to the same there. Such a path is marked.
    fn uses_path_of_args(&mut self, tokens: &[TokenTree], path: &[String], may_call: bool) -> bool {
        let Some(InArgs {
            at,
            call,
            is_direct,
        }) = self.in_args(tokens)
        else {
            return false;
        };
        let read = call.args.paths.get(&at).filter(|there| {
            // Where it was taken for a variable, it was not reported.
            let is_variable = path.len() == 1 && call.body.is_variable(at, there.is_called);
            !is_variable && there.path == path && (there.may_call || !may_call)
        });
        let is_same = read.is_some()
            && self
                .scopes
                .resolves_alike(path, Namespace::Value, |scope| !self.generated[scope]);
        match is_same {
            true => self.used.add_item(at),
            false => self.used.add_other_item(at),
        }
        is_same && is_direct
    }

    /// Whether a path in the arguments of a call in the body is the name of an item that the call
    /// generates: it is read in the generated code only. Such a name has no mark, but there are no
    /// marks if it is not certain which macro the call is one of ([`CallArgs::NotExpanded`]).
    fn is_declared_from_args(&self, path: &[String]) -> bool {
        let mut calls = self.args_of.iter();
        matches!(self.text.code, CodeText::Body(_))
            && calls.any(|call| self.scopes.is_generated_by(path, *call))
    }

    /// The same as [`Self::uses_path_of_args`] for a method call, whose receiver has the type `ty`.
    fn uses_method_of_args(&mut self, tokens: &[TokenTree], at: usize, ty: Option<&Ty>) -> bool {
        let with_dot = &tokens[at.saturating_sub(1)..=at];
        let Some(is_direct) = self.in_args(with_dot).map(|both| both.is_direct) else {
            return false;
        };
        let Some(InArgs { at, call, .. }) = self.in_args(&tokens[at..=at]) else {
            return false;
        };
        let there = call.body.types.receivers.get(&at);
        let is_same = call.args.methods.contains(&at) && is_read_as(there, ty);
        if is_same {
            self.used.add_item(at);
        }
        is_same && is_direct
    }

    /// The same for a call of a macro that neither the body nor the program defines.
    fn uses_macro_of_args(&mut self, tokens: &[TokenTree], path: &[String]) -> bool {
        let Some(InArgs {
            at,
            call,
            is_direct,
        }) = self.in_args(tokens)
        else {
            return false;
        };
        let there = call.args.calls.get(&at);
        let is_same = there.is_some_and(|there| there.path == *path);
        if is_same {
            self.used.add_item(at);
        }
        is_same && is_direct
    }

    /// Adds a macro that the text defines. Which macro a call in the rules of another macro refers
    /// to is not always known, so the rules of one that is defined there are read here.
    fn define(&mut self, name: &Ident, rules: TokenStream) {
        let definition = match &self.text.code {
            CodeText::Body(_) => {
                let definition = Rc::new(Definition::in_body(name, &rules));
                self.local.push(Rc::clone(&definition));
                Some(definition)
            }
            // The calls of it are in the expansion.
            CodeText::Piece {
                expansion, number, ..
            } => {
                let at = name.span().byte_range().start;
                expansion.piece(*number).defined(at).cloned()
            }
            CodeText::Rules(_) => {
                self.tokens(rules);
                let read = Definition::without_rules(name.to_string());
                self.local.push(Rc::new(read));
                None
            }
        };
        if let Some(definition) = definition {
            let defined = DefinedIn {
                text: Some(Rc::clone(&self.text)),
                owner: self.owner.clone(),
                bounds: self.bounds.clone(),
            };
            let id = definition.id().clone();
            self.definitions.all.insert(id, defined);
        }
    }

    /// Reads the code that a macro call leads to. Returns the index at which to continue: those of a
    /// call in the body are read here, and others with the rest of the tokens, unless the call is in
    /// generated code and is expanded there.
    fn macro_call(&mut self, tokens: &[TokenTree], at: usize, name: &NameInTokens) -> usize {
        let NameInTokens { path, end, .. } = name;
        let place = start_of(&tokens[at]);
        let bang = tokens.get(*end).map_or(place, start_of);
        let call = MacroCall {
            path,
            args: args_after(tokens, *end),
            at: place,
            bang,
        };
        let text = Rc::clone(&self.text);
        match &text.code {
            CodeText::Body(_) => {
                let args_of_call = self.outermost_call(&call);
                if let Some(TokenTree::Group(args)) = tokens.get(end + 1) {
                    let within = self.counted.within(place, args_of_call);
                    let around = std::mem::replace(&mut self.counted, within);
                    self.args_of.push(bang);
                    self.group(args);
                    self.args_of.pop();
                    self.counted = around;
                    return end + 2;
                }
            }
            CodeText::Rules(_) => {
                let before = at.checked_sub(1).map(|before| &tokens[before]);
                let is_crate = path.first().is_some_and(|first| first == "crate");
                self.call_in_rules(&call, is_punct(before, '$') && !is_crate);
            }
            CodeText::Piece {
                expansion, number, ..
            } => match expansion.piece(*number).called(bang) {
                Some(Called::Piece {
                    number,
                    args,
                    is_known,
                    ..
                }) => {
                    self.nested_call(&call, expansion, *number, args);
                    if !is_known {
                        for at in args {
                            self.use_unknown(text.written(*at));
                        }
                    }
                    return end + 2;
                }
                Some(Called::Rules {
                    definition, local, ..
                }) => {
                    let outer = std::mem::replace(&mut self.local, local.clone());
                    self.rules(definition);
                    self.local = outer;
                }
                Some(Called::NotCode) => return end + 2,
                None => {
                    if !self.uses_macro_of_args(&tokens[at..*end], path) {
                        self.visitor.unknown_macro(path);
                    }
                }
            },
        }
        *end
    }

    /// Reads the code that a call in the body leads to.
    fn outermost_call(&mut self, call: &MacroCall<'_>) -> CallArgs {
        let text = Rc::clone(&self.text);
        let CodeText::Body(calls) = &text.code else {
            return CallArgs::AsWritten;
        };
        if calls.takes_no_code(call.bang) {
            return CallArgs::NotCode;
        }
        if !self.counted.item(call.at) {
            return CallArgs::AsWritten;
        }
        let Some(called) = calls.at(call.bang) else {
            self.visitor.unknown_macro(call.path);
            return CallArgs::AsWritten;
        };
        self.local.clone_from(&called.local);
        let mut args = ReadArgs::default();
        args.add(call.args.clone());
        self.definitions.body.text = Some(Rc::clone(&self.text));
        self.call = Some(CallSite {
            body: Rc::clone(&self.text),
            args: Rc::new(args),
            place: (self.text.id, call.at),
            bang: call.bang,
        });
        self.used = UsedArgs::default();
        let mut is_expanded = false;
        match &called.code {
            CodeOfCall::Expanded { expansion, .. } => {
                let (number, args) = expansion.outermost();
                self.piece(expansion, number, args, call);
                let is_cut = std::mem::take(&mut self.code_read).is_cut;
                if is_cut {
                    self.rules(&called.definition);
                } else if self.used.has_others() {
                    let types = self.types_of_args(args);
                    self.used.set_types(args, types);
                }
                is_expanded = !is_cut && called.is_known;
                self.use_definitions(expansion.defines());
                self.local.extend(expansion.defines().iter().cloned());
            }
            CodeOfCall::Rules(_) | CodeOfCall::Left => self.rules(&called.definition),
        }
        self.call = None;
        self.code_read = CodeRead::default();
        self.types = TypeCache::default();
        self.kept.clear();
        self.read_as_code.clear();
        let used = std::mem::take(&mut self.used);
        match is_expanded {
            true => CallArgs::Expanded(used),
            false => CallArgs::NotExpanded,
        }
    }

    /// The types that the arguments of the call have in the code that was read for it. `args` are the
    /// positions of their tokens. Of an expression that has several types there, a linear one is
    /// taken: that value must be consumed.
    fn types_of_args(&self, args: &[usize]) -> BTreeMap<(usize, usize), Ty> {
        let numbers = args.iter().enumerate();
        let numbers: HashMap<usize, usize> = numbers.map(|(number, at)| (*at, number)).collect();
        let mut types: BTreeMap<(usize, usize), Ty> = BTreeMap::new();
        for text in &self.kept {
            let CodeText::Piece {
                expansion, number, ..
            } = &text.code
            else {
                continue;
            };
            let tokens = &expansion.piece(*number).tokens;
            let mut exprs: Vec<_> = text.types.exprs().collect();
            exprs.sort_by_key(|(range, _)| (range.start, range.end));
            for (range, ty) in exprs {
                if !self.read_as_code.contains(&(text.id, range.start)) {
                    continue;
                }
                let numbers = tokens.range(range).map(|(_, token)| {
                    let Source::Body(at) = token.written.source() else {
                        return None;
                    };
                    numbers.get(&at).copied()
                });
                let Some((first, last)) = one_after_another(numbers) else {
                    continue;
                };
                let is_linear = |ty: &Ty| self.environment.symbols.is_linear(ty);
                let known = types.entry((args[first], args[last]));
                let known = known.or_insert_with(|| ty.clone());
                if !is_linear(known) && is_linear(ty) {
                    *known = ty.clone();
                }
            }
        }
        types
    }

    /// Marks the arguments in the rules of macros that are in scope after the call in the body: what
    /// becomes of them is up to the calls of these macros.
    fn use_definitions(&mut self, definitions: &[Rc<Definition>]) {
        for definition in definitions {
            for (at, _) in definition.positions() {
                self.use_unknown(definition.written(at, 0));
            }
        }
    }

    /// Marks a token that is written here, if that is in the body, as one of which it is not known
    /// what becomes of it.
    fn use_unknown(&mut self, written: Option<Written>) {
        if let Some(Source::Body(at)) = written.map(|written| written.source()) {
            self.used.add_unknown(at);
        }
    }

    /// Reads the piece of a call in generated code.
    fn nested_call(
        &mut self,
        call: &MacroCall<'_>,
        expansion: &Rc<Expansion>,
        number: usize,
        args: &[usize],
    ) {
        let Some(outer) = self.call.clone() else {
            return;
        };
        let mut site = outer.clone();
        if let Some(written) = self.text.written(call.at) {
            if written.origin.is_call_site()
                && let Some(read) = outer.args.calls.get(&written.at)
                && read.path == call.path
            {
                // It is read among the arguments as well.
                let there = match &outer.body.code {
                    CodeText::Body(calls) => calls.at(read.bang),
                    CodeText::Piece { .. } | CodeText::Rules(_) => None,
                };
                let id = expansion.piece(number).definition.id();
                let is_same_macro = there.is_some_and(|there| there.definition.id() == id);
                let around = self.scopes.marks_among(|scope| !self.generated[scope]);
                if is_same_macro
                    && around == self.scopes.marks()
                    && self.has_variables_of_args(&outer.body, read, call.bang, args)
                {
                    self.used.add_item(written.at);
                    return;
                }
            }
            if let Source::Body(at) = written.source() {
                site.place = (outer.body.id, at);
            }
        }
        self.call = Some(site);
        self.piece(expansion, number, args, call);
        self.call = Some(outer);
    }

    /// Whether the arguments of a macro call, itself among the arguments of the call in the `body`,
    /// name the same variables in the current text as there. `args` are their positions here.
    fn has_variables_of_args(
        &self,
        body: &Text,
        read: &ReadCall,
        bang: usize,
        args: &[usize],
    ) -> bool {
        let here = self.text.types.given.get(&bang);
        let there = body.types.given.get(&read.bang);
        args.iter().all(|at| {
            let written = self.text.written(*at);
            let written = written.filter(|written| written.origin.is_call_site());
            let there = written.and_then(|written| there?.get(&written.at));
            match (here.and_then(|here| here.get(at)), there) {
                (None, None) => true,
                (Some(here), Some(there)) => {
                    (here.certainty == Certainty::Certain || here.certainty == there.certainty)
                        && here.binding == there.binding
                        && is_read_as(there.ty.as_ref(), here.ty.as_ref())
                }
                _ => false,
            }
        })
    }

    /// Whether some code of macros is still to be read in the current scopes, with these variables
    /// around it: in equal ones, it means the same. So a macro that calls itself, and one that is
    /// called many times, come to an end.
    fn is_to_read(&mut self, unit: Unit, call: &CallSite, variables: String) -> bool {
        let is_full = self.code_read.all.len() >= MAX_READ;
        if is_full && matches!(unit, Unit::Piece(_)) {
            self.code_read.is_cut = true;
            return false;
        }
        let read = (unit, self.scopes.marks(), call.place, variables);
        self.code_read.all.insert(read)
    }

    /// The same for all the rules of a macro. The scopes in rules are told apart by where they are
    /// written, as they are entered anew with each reading of the rules: so a macro that calls
    /// itself in a block with an item comes to an end, too.
    fn are_rules_to_read(&mut self, id: &MacroId, call: &CallSite) -> bool {
        let (mut in_rules, mut marks) = (Vec::new(), Vec::new());
        if self.code_read.all.len() < MAX_READ {
            // Of a scope that is entered more than once, only the innermost one matters, as in
            // `Scopes::marks`.
            for scope in self.in_rules.iter().rev().flatten() {
                if !in_rules.contains(scope) {
                    in_rules.push(scope.clone());
                }
            }
            // A macro whose rules are being read leads to itself, in any order of its blocks, which
            // are too many to read. What each of the blocks declares is seen without the others.
            if self.open_rules.contains(id) {
                in_rules.truncate(1);
            }
            let around = self.scopes.depth() - self.in_rules.len();
            marks = self.scopes.marks_among(|scope| scope < around);
        }
        let unit = Unit::Rules(id.clone(), in_rules);
        let read = (unit, marks, call.place, String::new());
        self.code_read.all.insert(read)
    }

    /// Reads the piece that a call in the current text leads to.
    fn piece(
        &mut self,
        expansion: &Rc<Expansion>,
        number: usize,
        args: &[usize],
        from: &MacroCall<'_>,
    ) {
        let Some(call) = self.call.clone() else {
            return;
        };
        // A macro that calls itself without end, which rustc rejects. The scopes of the items that
        // it generates tell each of its calls from the one before.
        if self.open.contains(&number) {
            return;
        }
        let piece = expansion.piece(number);
        let defined = self.definitions.of(&piece.definition);
        let given = self.text.types.given.get(&from.bang);
        let around = self.around(piece, args, given, defined.variables(&piece.definition));
        let types = PieceTypes {
            environment: self.environment,
            call: call.bang,
            expansion,
            definitions: &self.definitions,
            cache: &self.types,
        };
        let variables = types.variables(piece, args, given);
        let text = format!("{variables:?} {around:?}");
        if !self.is_to_read(Unit::Piece(number), &call, text) {
            return;
        }
        let types = PieceTypes {
            environment: self.environment,
            call: call.bang,
            expansion,
            definitions: &self.definitions,
            cache: &self.types,
        };
        let inferred = types.of(number, &self.scopes, variables);
        let code = CodeText::Piece {
            call: call.bang,
            expansion: Rc::clone(expansion),
            number,
        };
        let types = Rc::clone(&inferred.types);
        // The members of a type are not in scope in one another.
        let members = match self.text.member_calls.get(&from.bang) {
            Some(CallPosition::Statement | CallPosition::Module) | None => None,
            Some(position) => items_of(piece, *position),
        };
        let syntax = members.map_or_else(|| Syntax::Blocks(piece.blocks()), Syntax::Members);
        let text = Rc::new(self.new_text(code, types, around, &syntax));
        self.open.push(number);
        self.code_of_macro(piece.code.clone(), text, defined);
        self.open.pop();
    }

    /// The names in a piece that refer to a variable where they are written. `args` are the
    /// positions of the arguments in the current text, `given` the variables around the call that
    /// these name, and `defined` those around the macro.
    fn around(
        &self,
        piece: &Piece,
        args: &[usize],
        given: Option<&Passed>,
        defined: Option<&Passed>,
    ) -> BTreeMap<usize, Certainty> {
        let certainty = |from: TokenFrom| match from {
            TokenFrom::Args(number) => {
                let is_variable = self.text.is_variable_for(piece, *args.get(number)?, given);
                is_variable.then_some(Certainty::Certain)
            }
            TokenFrom::Rules(at) => {
                let variable = defined?.get(&piece.definition.defined_at(at)?);
                variable.map(|variable| variable.certainty)
            }
        };
        let tokens = piece.tokens.iter();
        tokens
            .filter_map(|(at, token)| Some((*at, certainty(token.from)?)))
            .collect()
    }

    /// Reads all the rules of a macro.
    fn rules(&mut self, definition: &Rc<Definition>) {
        let Some(call) = self.call.clone() else {
            return;
        };
        if !self.are_rules_to_read(definition.id(), &call) {
            return;
        }
        let defined = self.definitions.of(definition);
        let mut types = BodyTypes::default();
        if let Some(text) = &defined.text {
            for (at, there) in definition.positions() {
                let name = text.types.names.get(&there);
                types.names.extend(name.map(|name| (at, *name)));
                let binding = text.types.bindings.get(&there);
                types
                    .bindings
                    .extend(binding.map(|binding| (at, binding.clone())));
                let receiver = text.types.receivers.get(&there);
                types.receivers.extend(receiver.map(|ty| (at, ty.clone())));
            }
        }
        // What its `impl`s are for depends on the scopes around the call.
        let mut blocks = Vec::new();
        take_blocks(definition.plain.clone(), &mut blocks);
        let code = CodeText::Rules(Rc::clone(definition));
        let syntax = Syntax::Blocks(&blocks);
        let types = Rc::new(types);
        let text = Rc::new(self.new_text(code, types, BTreeMap::new(), &syntax));
        self.open_rules.push(definition.id().clone());
        self.code_of_macro(definition.plain.clone(), text, defined);
        self.open_rules.pop();
    }

    /// Reads the rules of the macro that a call in the rules of another one names.
    fn call_in_rules(&mut self, call: &MacroCall<'_>, is_of_metavariable: bool) {
        if is_of_metavariable {
            // It may be any macro of the body.
            for one in self.local.clone() {
                self.rules(&one);
            }
        }
        let definition = self.environment.symbols.definition_of(&BodyCall {
            path: call.path,
            args: &call.args,
            module: self.environment.module,
            local: &self.local,
        });
        match definition {
            Some(definition) => self.rules(&definition),
            None => self.visitor.unknown_macro(call.path),
        }
    }

    /// Reads the code of a macro. The items that it names are resolved in the current scopes.
    fn code_of_macro(&mut self, code: TokenStream, text: Rc<Text>, defined: DefinedIn) {
        self.kept.push(Rc::clone(&text));
        let outer = self.scopes.in_text(text.code.clone());
        let text = std::mem::replace(&mut self.text, text);
        let owner = std::mem::replace(&mut self.owner, defined.owner);
        let bounds = std::mem::replace(&mut self.bounds, defined.bounds);
        let macros = self.local.len();
        self.tokens(code);
        self.local.truncate(macros);
        self.scopes.in_text(outer);
        self.text = text;
        self.owner = owner;
        self.bounds = bounds;
    }
}

/// A macro call among the tokens of the current text.
struct MacroCall<'t> {
    path: &'t [String],
    args: TokenStream,
    /// The position of the first name of the path.
    at: usize,
    /// The position of the `!`.
    bang: usize,
}

/// The first and the last of these numbers, if each is known and one more than the one before.
fn one_after_another(mut numbers: impl Iterator<Item = Option<usize>>) -> Option<(usize, usize)> {
    let first = numbers.next()??;
    let last = numbers.try_fold(first, |last, next| next.filter(|next| *next == last + 1))?;
    Some((first, last))
}

/// Whether a receiver of the type `ty` in generated code was read as such where it is written, with
/// the type `there`. If the type is not known in the generated code, nothing new is.
fn is_read_as(there: Option<&Ty>, ty: Option<&Ty>) -> bool {
    ty.is_none_or(|ty| there.is_some_and(|there| is_same_type(there, ty)))
}

/// Whether the two are equal, also in where they are declared.
pub(crate) fn is_same_type(one: &Ty, other: &Ty) -> bool {
    let mut args = one.args.iter().zip(&other.args);
    one == other && one.home == other.home && args.all(|(one, other)| is_same_type(one, other))
}

pub(crate) fn is_punct(token: Option<&TokenTree>, ch: char) -> bool {
    matches!(token, Some(TokenTree::Punct(p)) if p.as_char() == ch)
}
