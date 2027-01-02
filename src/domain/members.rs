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

use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

use proc_macro2::{Delimiter, TokenStream, TokenTree};
use syn::visit::{self, Visit};

use crate::domain::body::take_blocks;
use crate::domain::expanded_body::Root;
use crate::domain::generated_items::CallPosition;
use crate::domain::macros::{
    BodyCall, Definition, MacroId, MacroKind, call_before, local_definition,
};
use crate::domain::scopes::{BlockItems, Scopes};
use crate::domain::symbols::{Callee, Home, Open, Symbols, Ty, names_of};
use crate::domain::type_facts::{Collector, TypeFacts};
pub(crate) use crate::domain::type_facts::{Member, is_same_type, written};
use crate::domain::types::Returns;
use crate::domain::word::Word;

/// What is known around the function bodies of a check.
#[derive(Clone, Copy)]
pub(crate) struct Environment<'a> {
    pub(crate) symbols: &'a Symbols,
    pub(crate) module: &'a str,
    /// Whom the inference asks what a call returns. What reads the calls that stay hands it on.
    pub(crate) returns: Returns<'a>,
    /// What the code around the code to read declares (empty: the code is a whole body). For
    /// [`code_of_call`](crate::domain::call_code::code_of_call), it has what the text given to it
    /// declares as well.
    pub(crate) members: &'a Members,
    /// Which type parameters are effects there (empty: the code is in no function).
    pub(crate) open: &'a Open,
}

/// What starts at a `{` of a body.
pub(crate) enum Brace {
    /// A block, or a `mod` in the body, with its items.
    Scope(BlockItems),
    /// The members of an `impl` or a trait, with the type that `Self` refers to in them.
    Members(Ty),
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
///   6. nothing of these                   --> Method::NotFound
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
    /// What the types and the traits of the body have.
    pub(crate) facts: TypeFacts,
    /// Whether a macro call of the body may implement `Deref` for any of its types.
    may_deref: bool,
}

/// What a method call on a value of a type of a body refers to.
pub(crate) enum Method<T> {
    /// A method that the body declares, or a derived one.
    OfBody,
    /// None that is known: neither the type nor what it dereferences to has one.
    NotFound,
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
            may_deref: macros_may_deref(&Root::Block(block), &scopes),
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
        self.may_deref = self.may_deref || macros_may_deref(code, scopes);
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
            match self.facts.find(&ty.home, name, true, &provided) {
                Member::InBody => return Method::OfBody,
                Member::Provided(provided) => return Method::Provided(provided),
                Member::Unknown => {}
            }
            let own = self.facts.of.get(&ty.home);
            if own.is_some_and(|own| own.derived.contains(name.key())) {
                return Method::OfBody;
            }
            let Some(target) = self.facts.target_of(&ty) else {
                // A trait has no `impl Deref` that its supertraits do not show.
                let may_deref = self.may_deref || own.is_some_and(|own| own.may_deref);
                let is_trait = own.is_some_and(|own| own.is_trait);
                return match may_deref && !is_trait {
                    true => Method::Of(Ty::unknown()),
                    false => Method::NotFound,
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

    /// Whether a macro call of the code may implement `Deref` for one of its types, and so may be
    /// one that gives a type what is not known.
    pub(crate) fn may_deref(&self) -> bool {
        self.may_deref
    }

    /// [`TypeFacts::find`]
    pub(crate) fn find<T>(
        &self,
        of: &Home,
        name: &Word,
        takes_self: bool,
        provided: impl FnOnce(&[Ty], bool) -> Option<T>,
    ) -> Member<T> {
        self.facts.find(of, name, takes_self, provided)
    }

    /// [`TypeFacts::declares_method`]
    pub(crate) fn declares_method(&self, of: &Home, name: &Word) -> bool {
        self.facts.declares_method(of, name)
    }

    /// [`TypeFacts::cloned_fields`]
    pub(crate) fn cloned_fields(&self, ty: &Ty) -> Vec<(String, Ty)> {
        self.facts.cloned_fields(ty)
    }

    /// [`TypeFacts::derives_clone`]
    pub(crate) fn derives_clone(&self, ty: &Ty) -> bool {
        self.facts.derives_clone(ty)
    }

    /// [`TypeFacts::target_of`]
    pub(crate) fn target_of(&self, ty: &Ty) -> Option<Ty> {
        self.facts.target_of(ty)
    }
}
/// Whether the code that the macro calls of some code lead to may have an `impl Deref`
/// ([`Members`]).
fn macros_may_deref(code: &Root<'_>, scopes: &Scopes<'_>) -> bool {
    // Of tokens, which have no tree, the blocks among them do.
    let mut blocks = Vec::new();
    if let Root::Tokens(tokens) = code {
        take_blocks((*tokens).clone(), &mut blocks);
    }
    let mut calls = CallsInTree::default();
    match *code {
        Root::Block(block) => calls.visit_block(block),
        Root::Statements(stmts) => stmts.iter().for_each(|stmt| calls.visit_stmt(stmt)),
        Root::Value(value) => calls.visit_expr(value),
        Root::Type(ty) => calls.visit_type(ty),
        Root::Pattern(pat) => calls.visit_pat(pat),
        Root::Impl(items) => items.iter().for_each(|item| calls.visit_impl_item(item)),
        Root::Trait(items) => items.iter().for_each(|item| calls.visit_trait_item(item)),
        Root::Extern(items) => items.iter().for_each(|item| calls.visit_foreign_item(item)),
        Root::Tokens(_) => blocks.iter().for_each(|block| calls.visit_block(block)),
    }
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

    /// What collects the declarations at the current place.
    fn collector(&mut self) -> Collector<'_, 'a> {
        Collector {
            facts: &mut self.members.facts,
            scopes: self.scopes,
        }
    }

    fn add(&mut self, at: syn::token::Brace, brace: Brace) {
        let at = at.span.open().byte_range().start;
        self.starts.insert(at, brace);
    }

    /// Adds the members of the types that the macro calls among some statements declare around them.
    fn declare_statements(&mut self, stmts: &[syn::Stmt]) {
        for stmt in stmts {
            if let syn::Stmt::Macro(call) = stmt {
                self.collector()
                    .declare_generated(&call.mac, CallPosition::Statement);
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
                self.collector()
                    .declare_generated(&call.mac, CallPosition::Module);
            }
        }
        visit::visit_item_mod(self, item);
        self.scopes.leave();
    }

    fn visit_item_struct(&mut self, item: &'ast syn::ItemStruct) {
        self.collector().declare_struct(item);
        visit::visit_item_struct(self, item);
    }

    fn visit_item_enum(&mut self, item: &'ast syn::ItemEnum) {
        self.collector().declare_enum(item);
        visit::visit_item_enum(self, item);
    }

    fn visit_item_union(&mut self, item: &'ast syn::ItemUnion) {
        self.collector().declare_union(item);
        visit::visit_item_union(self, item);
    }

    fn visit_item_impl(&mut self, item: &'ast syn::ItemImpl) {
        let of = self.scopes.owner_in_impl(item, None);
        self.add(item.brace_token, Brace::Members(of));
        self.collector().declare_impl(item);
        visit::visit_item_impl(self, item);
    }

    fn visit_item_trait(&mut self, item: &'ast syn::ItemTrait) {
        let of = self.scopes.owner_in_trait(item);
        self.add(item.brace_token, Brace::Members(of));
        self.collector().declare_trait(item);
        visit::visit_item_trait(self, item);
    }

    fn visit_macro(&mut self, call: &'ast syn::Macro) {
        self.add_tokens(call.tokens.clone());
    }
}

pub(crate) fn is_punct(token: Option<&TokenTree>, ch: char) -> bool {
    matches!(token, Some(TokenTree::Punct(p)) if p.as_char() == ch)
}
