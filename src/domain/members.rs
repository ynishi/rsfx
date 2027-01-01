//! What the `impl`s, the traits and the types of a body declare ([`Members`]), and which `{` of a text
//! starts a block, a `mod` or the members of an `impl` ([`Brace`]).
//!
//! ```text
//! a text --> syntax tree --> Braces --> Brace:   the scope or the type that starts at a `{`
//!                                   \-> Members: the functions of each type, and the fields that its
//!                                                clone clones
//! ```
//!
//! The items that a macro call generates are in scope around the call as well. Their members are
//! added with those of the code around the call, and again with the text that has the code.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use proc_macro2::{Delimiter, Ident, TokenStream, TokenTree};
use quote::ToTokens;
use syn::visit::{self, Visit};

use crate::domain::body::take_blocks;
use crate::domain::expanded_body::Root;
use crate::domain::generated_items::{CallPosition, GeneratedItem, generated_at};
use crate::domain::macros::{
    BodyCall, Definition, MacroId, MacroKind, call_before, local_definition,
};
use crate::domain::scopes::{BlockItems, Namespace, Scopes};
use crate::domain::symbols::{
    Callee, Fields, Found, Home, Symbols, Ty, idents_of, is_for_any_type, is_std, names_of,
    type_params,
};
use crate::domain::trait_impls::{derived_methods, derives_in, may_derive_clone};
use crate::domain::types::ReturnTypes;
use crate::domain::word::Word;

/// What is known around the function bodies of a check.
#[derive(Clone, Copy)]
pub(crate) struct Environment<'a> {
    pub(crate) symbols: &'a Symbols,
    pub(crate) module: &'a str,
    pub(crate) returns: &'a dyn ReturnTypes,
    /// What the body declares that the code to read is a part of (empty: the code is a whole body).
    pub(crate) members: &'a Members,
}

/// What starts at a `{` of a body.
pub(crate) enum Brace {
    /// A block, or a `mod` in the body, with its items.
    Scope(BlockItems),
    /// The members of an `impl` or a trait, with the type that `Self` refers to in them.
    Members(Ty),
}

/// A type as written, by the segments of its path.
pub(crate) fn written(path: Vec<Word>) -> Ty {
    let name = path.last().map_or("", Word::written);
    Ty::named(name).at(Home::Written(path))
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
    pub(crate) names: BTreeSet<Word>,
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
    functions: BTreeMap<Word, bool>,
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
    params: Vec<Word>,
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
    pub(crate) fn of_body(block: &syn::Block, scopes: Scopes<'_>) -> Self {
        Self::with_braces(block, scopes).0
    }

    /// The same, with what each `{` of the body means for names, by its position.
    pub(crate) fn with_braces(
        block: &syn::Block,
        mut scopes: Scopes<'_>,
    ) -> (Self, HashMap<usize, Brace>) {
        let mut members = Self {
            may_deref: macros_may_deref(block, &scopes),
            ..Self::default()
        };
        let mut braces = Braces::new(&mut scopes, &mut members);
        braces.visit_block(block);
        let starts = braces.starts;
        (members, starts)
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
        name: &Word,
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
        name: &Word,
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
            if own.is_some_and(|own| own.derived.contains(name.key())) {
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
        name: &Word,
    ) -> Method<Callee<'s>> {
        self.method(ty, name, |traits, is_trait| {
            symbols.method_of_traits(traits, is_trait, name)
        })
    }

    /// Whether an `impl` of the body declares a method `name` of the type at `of`, one of the body
    /// or of a module.
    pub(crate) fn declares_method(&self, of: &Home, name: &Word) -> bool {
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
        name: &Word,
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
    fn add_functions(&mut self, functions: BTreeMap<Word, bool>) {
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
            syn::ImplItem::Type(item) if Word::of(&item.ident) == "Target" => {
                Some(Ty::full(&item.ty))
            }
            _ => None,
        });
        let written = written.unwrap_or_else(Ty::unknown);
        let args = of.args.iter();
        Self {
            ty: written.mark_params(&type_params(&block.generics)),
            params: args
                .map(|arg| match arg.param_name() {
                    Some(_) => arg.name.clone(),
                    None => Word::from_source(""),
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
fn named_function(sig: &syn::Signature) -> (Word, bool) {
    (Word::of(&sig.ident), sig.receiver().is_some())
}

/// Whether the code that the macro calls of a body lead to may have an `impl Deref`
/// ([`Members`]).
fn macros_may_deref(block: &syn::Block, scopes: &Scopes<'_>) -> bool {
    let mut calls = CallsInTree::default();
    calls.visit_block(block);
    let mut search = DerefSearch {
        symbols: scopes.symbols(),
        module: scopes.module(),
        local: calls.definitions,
        read: BTreeSet::new(),
    };
    calls.all.iter().any(|(call, is_statement)| {
        let (path, args) = (names_of(&call.path), &call.tokens);
        let is_code = matches!(call.delimiter, syn::MacroDelimiter::Brace(_));
        search.is_in_call(&path, args, *is_statement) || search.is_in(args.clone(), is_code)
    })
}

/// The macro calls of a body, without those in the arguments of another one.
#[derive(Default)]
struct CallsInTree<'t> {
    /// Each with whether it is in the place of a statement, an item or a member.
    all: Vec<(&'t syn::Macro, bool)>,
    /// The `macro_rules!`s of the body, also those among the arguments of a call and in rules.
    definitions: Vec<Rc<Definition>>,
}

impl<'t> Visit<'t> for CallsInTree<'t> {
    fn visit_stmt(&mut self, stmt: &'t syn::Stmt) {
        match stmt {
            syn::Stmt::Expr(syn::Expr::Macro(call), _) => self.add(&call.mac),
            _ => visit::visit_stmt(self, stmt),
        }
    }

    fn visit_stmt_macro(&mut self, call: &'t syn::StmtMacro) {
        self.add(&call.mac);
    }

    fn visit_item_macro(&mut self, item: &'t syn::ItemMacro) {
        match &item.ident {
            // The rules count where the macro is called.
            Some(name) => {
                let definition = Definition::in_body(name, &item.mac.tokens);
                self.definitions.push(Rc::new(definition));
                definitions_in(item.mac.tokens.clone(), &mut self.definitions);
            }
            None => self.add(&item.mac),
        }
    }

    fn visit_impl_item_macro(&mut self, item: &'t syn::ImplItemMacro) {
        self.add(&item.mac);
    }

    fn visit_trait_item_macro(&mut self, item: &'t syn::TraitItemMacro) {
        self.add(&item.mac);
    }

    fn visit_foreign_item_macro(&mut self, item: &'t syn::ForeignItemMacro) {
        self.add(&item.mac);
    }

    fn visit_macro(&mut self, call: &'t syn::Macro) {
        self.add_call(call, false);
    }
}

impl<'t> CallsInTree<'t> {
    /// Adds a call in the place of a statement, an item or a member.
    fn add(&mut self, call: &'t syn::Macro) {
        self.add_call(call, true);
    }

    fn add_call(&mut self, call: &'t syn::Macro, is_statement: bool) {
        self.all.push((call, is_statement));
        definitions_in(call.tokens.clone(), &mut self.definitions);
    }
}

/// Collects the `macro_rules!`s among some tokens, at any depth.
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

/// The search of [`macros_may_deref`] in the arguments and the rules of macros.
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
    /// Deref`. `is_code`: they are in a `{ .. }`, so the first of them starts a statement or an item.
    fn is_in(&mut self, tokens: TokenStream, is_code: bool) -> bool {
        let tokens: Vec<TokenTree> = tokens.into_iter().collect();
        tokens.iter().enumerate().any(|(at, token)| match token {
            TokenTree::Ident(name) => Word::of(name) == "Deref",
            TokenTree::Punct(p) if p.as_char() == '!' => self.is_at_call(&tokens, at, is_code),
            TokenTree::Group(group) => {
                // `$(..)*` repeats what is in it.
                let is_repeated = is_punct(before(&tokens, at), '$');
                let is_code = group.delimiter() == Delimiter::Brace || (is_repeated && is_code);
                self.is_in(group.stream(), is_code)
            }
            _ => false,
        })
    }

    /// The same, for the rules of the macro of the call whose `!` is at the index `bang`, if there
    /// is one.
    fn is_at_call(&mut self, tokens: &[TokenTree], bang: usize, is_code: bool) -> bool {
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
        self.is_in_call(&path, &args, starts_statement(tokens, start, is_code))
    }

    /// The same for a call with this path. `is_statement`: it may be in the place of a statement or
    /// an item.
    fn is_in_call(&mut self, path: &[Word], args: &TokenStream, is_statement: bool) -> bool {
        let call = BodyCall {
            path,
            args,
            module: self.module,
            local: &self.local,
        };
        // Which of the macros of the body of one name it is depends on the place of the call.
        let named = self
            .local
            .iter()
            .filter(|one| matches!(path, [only] if only == one.name()));
        let mut called: Vec<Rc<Definition>> = named.cloned().collect();
        if called.is_empty() {
            called.extend(self.symbols.definition_of(&call));
        }
        if called.is_empty() {
            let is_known = matches!(
                self.symbols.kind_of_macro(&call),
                MacroKind::Standard | MacroKind::NotCode
            ) || path.last().is_some_and(|name| is_macro_of_std(name.key()));
            return !is_known && is_statement;
        }
        called
            .into_iter()
            .any(|one| self.read.insert(one.id().clone()) && self.is_in(one.plain.clone(), false))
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
    /// The scopes around the current place, in the text.
    scopes: &'s mut Scopes<'a>,
    members: &'s mut Members,
}

impl<'s, 'a> Braces<'s, 'a> {
    fn new(scopes: &'s mut Scopes<'a>, members: &'s mut Members) -> Self {
        Self {
            starts: HashMap::new(),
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
        let fields = [(Word::of(&item.ident).written().to_string(), &item.fields)];
        self.add_type(&item.ident, &item.attrs, &item.generics, fields);
    }

    fn declare_enum(&mut self, item: &syn::ItemEnum) {
        let variants = item.variants.iter();
        let fields = variants.map(|one| {
            let owner = format!(
                "{}::{}",
                Word::of(&item.ident).written(),
                Word::of(&one.ident).written()
            );
            (owner, &one.fields)
        });
        self.add_type(&item.ident, &item.attrs, &item.generics, fields);
    }

    fn declare_union(&mut self, item: &syn::ItemUnion) {
        let fields = syn::Fields::Named(item.fields.clone());
        let fields = [(Word::of(&item.ident).written().to_string(), &fields)];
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
        let functions: BTreeMap<Word, bool> = functions.collect();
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
            [root, module, name] => is_std(root.key()) && module == "ops" && name == "Deref",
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
        let mut of = written(vec![Word::of(name)]);
        of.args = params.iter().map(|param| Ty::param(param.key())).collect();
        let names: Vec<Word> = of.args.iter().map(|param| param.name.clone()).collect();
        // What `Self` refers to in the fields.
        let of = self.scopes.resolve_type(of, None);
        let found = |names: &[Word]| self.scopes.resolve(names, Namespace::Type).parts().0;
        let derives_clone = may_derive_clone(attrs, &found);
        let derives = attrs.iter().flat_map(|attr| derives_in(&attr.meta));
        let derives: Vec<_> = derives
            .map(|path| path.last().and_then(|name| derived_methods(name.key())))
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
                    shown: format!("{owner}.{}", name.written()),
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

    fn visit_macro(&mut self, call: &'ast syn::Macro) {
        self.add_tokens(call.tokens.clone());
    }
}

/// Whether the two are equal, also in where they are declared.
pub(crate) fn is_same_type(one: &Ty, other: &Ty) -> bool {
    let mut args = one.args.iter().zip(&other.args);
    one == other && one.home == other.home && args.all(|(one, other)| is_same_type(one, other))
}

pub(crate) fn is_punct(token: Option<&TokenTree>, ch: char) -> bool {
    matches!(token, Some(TokenTree::Punct(p)) if p.as_char() == ch)
}
