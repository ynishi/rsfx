//! Finds the names in the code of a body, a contract or a declaration that refer to no variable, and
//! how an expression uses each. What a name means for a check is decided by that check.
//!
//! ```text
//! body --> ExpandedBody::of --> tree --> Reader: a path         --> Name::Path
//!                                          |     a method call  --> Name::Method
//!                                          |     a macro call
//!                                          |       its arguments are expressions --> the tree
//!                                          |       they are not                  --> name_tokens
//!                                          v
//!                       a call that stays there --> code_of_call --> CallCode
//!                                                     its texts --> tree --> again as above
//!                                                     the rules ----------> name_tokens
//! ```
//!
//! [`read`] reads a whole text. The walk of effects ([`flow`](crate::domain::flow)) reads one call at
//! a time, from the place that it has come to ([`Here`]).
//!
//! What a name refers to is looked up by its position in the types of the text
//! ([`BodyTypes::names`]), and if it is no variable, in the scopes around it ([`Scopes::resolve`]).
//! What a call leads to is what the inference kept at the position of the name
//! ([`Context::leads_to`]); for a name that it does not read, such as one in the rules of a macro,
//! [`callees`] tells it from what is around the name.
//!
//! Read are the expressions, also those in types, such as the length of an array, and in the items
//! of a body. The names in patterns, types, attributes and `use`s are not.
//!
//! ## Roles
//!
//! The [`Role`] of a path is how an expression uses it. It is known in the arguments of a macro of
//! the standard library, and in the code of a macro. Not known is what another macro does with its
//! arguments: it may use them as patterns. So nothing in them has a role, nor in the code that a
//! call among them generates, nor in that of a call in a pattern or a type.
//!
//! ## Which path may be called
//!
//! A path of one segment may name a function that is called where the path is a value of its own: an
//! argument, an element of a tuple or an array, the value of a variable, or that of a block. One of
//! several segments always may ([`Name::Path`]).

use std::collections::HashMap;
use std::rc::Rc;

use proc_macro2::TokenStream;
use syn::visit::{self, Visit};
use syn::{Expr, Pat, Stmt};

use crate::domain::call_code::{CallCode, CodeOf, OwnText, code_of_call};
use crate::domain::callees::{self, PathUse, Target, Unsure};
use crate::domain::expanded_body::{CodeOfFn, Location, Root};
use crate::domain::generated_items::bang_of;
use crate::domain::macro_args::{Matches, macro_args, matches_args, std_macro, takes_pattern};
use crate::domain::macros::{
    BodyCall, CodeOfCall, Definition, MacroId, MacroKind, is_certainly_of,
};
use crate::domain::members::{Brace, Environment, Members};
use crate::domain::name_tokens::{read_rules, read_tokens};
use crate::domain::scopes::{Construction, Namespace, Resolved, Scopes};
use crate::domain::symbols::{Open, Ty, names_of, names_with_qself, thread_locals};
use crate::domain::types::{
    Around, AroundMacro, AroundMacros, Asking, BodyTypes, Passed, macros_of_text,
};
use crate::domain::word::Word;

/// A name that refers to no variable. The same one may be found again at the same
/// [place](Location::place).
pub(crate) enum Name<'n> {
    /// `resolved` is what it is as a value. `may_call` is false for a name of one segment that is
    /// neither called nor a value of its own, such as an operand: a function of that name is not
    /// called there. `at` is the position of the last segment in the text (`None`: the name is in
    /// the rules of a macro).
    Path {
        path: &'n [Word],
        role: Role,
        resolved: Resolved,
        may_call: bool,
        at: Option<usize>,
    },
    /// A method call. `ty` is the type of the receiver, if it was inferred, and `at` the position
    /// of the name, as for a path.
    Method {
        name: &'n Word,
        ty: Option<Ty>,
        at: Option<usize>,
    },
    /// A call of a macro that neither the body nor the program defines, with the position of its
    /// path, as for the others.
    Macro { path: &'n [Word], at: Option<usize> },
}

/// Receives each name, with what holds around it.
pub(crate) type Found<'f> = dyn FnMut(Name<'_>, &Context<'_, '_>, Location) + 'f;

/// What holds around a name.
pub(crate) struct Context<'r, 'a> {
    pub(crate) scopes: &'r Scopes<'a>,
    /// The type that `Self` refers to: none in the rules of a macro of a module that cannot be
    /// expanded.
    pub(crate) owner: Option<&'r Ty>,
    pub(crate) bounds: &'r HashMap<Word, Ty>,
    pub(crate) members: &'r Members,
    /// The types of the text with the name, with what the inference kept for its calls.
    types: &'r BodyTypes,
    /// Which type parameters are effects there.
    open: &'r Open,
}

impl Context<'_, '_> {
    /// What the name leads to: what the inference kept at its position, and for a name that it
    /// does not read, what [`callees`] tells from what is around it.
    pub(crate) fn leads_to(&self, asking: Asking<'_>, name: &Name<'_>) -> Rc<Target> {
        let at = match name {
            Name::Path { at, .. } | Name::Method { at, .. } => *at,
            Name::Macro { .. } => None,
        };
        let targets = self.types.targets.as_ref();
        let kept = at.and_then(|at| targets?.shared_at(at));
        if let Some(kept) = kept {
            return kept;
        }
        let site = self.site(asking);
        match name {
            Name::Method { name, ty, .. } => {
                callees::of_method(asking.callees(), &site, ty.as_ref(), name)
            }
            Name::Path { path, .. } => {
                let used = PathUse {
                    names: path,
                    qualified: None,
                    args: &[],
                    expected: None,
                    is_called: false,
                    is_of_reference: false,
                };
                callees::of_path(asking.callees(), &site, &used)
            }
            Name::Macro { .. } => Rc::new(Target::Unknown(Unsure::Path)),
        }
    }

    /// What `<ty as Clone>::clone` leads to here ([`callees::of_clone`]).
    pub(crate) fn clone_of(&self, asking: Asking<'_>, ty: &Ty) -> Rc<Target> {
        callees::of_clone(asking.callees(), &self.site(asking), ty)
    }

    /// The methods of this name, for a receiver of which no type tells them.
    pub(crate) fn by_name(&self, asking: Asking<'_>, name: &Word) -> Rc<Target> {
        callees::by_name(asking.callees().symbols(), name)
    }

    fn site<'s>(&'s self, asking: Asking<'_>) -> callees::Site<'s, 's> {
        asking.site(
            self.scopes,
            self.members,
            self.owner,
            self.bounds,
            self.open,
        )
    }
}

/// How an expression uses a path.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Role {
    /// As the path of a literal, of a call, or as a value: this makes a value if the path names a
    /// struct or a variant of that form.
    Makes(Construction),
    /// As an operand of `==` or `!=`, or as a reference to it: it is only compared. So are the values
    /// of `assert_eq!` and the like ([`compared`](crate::domain::macro_args::StdMacro::compared)).
    Compared,
    /// It is in a pattern or a type, or how it is used is not known.
    Unknown,
}

/// How the value of a macro call is used, and so that of the code that it generates.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Use {
    /// As any other value, or it is none.
    Value,
    /// As [`Role::Compared`].
    Compared,
    /// As [`Role::Unknown`].
    Unknown,
}

/// A path in the current text.
pub(crate) struct PathAt {
    /// The positions of its first and its last token.
    pub(crate) first: usize,
    pub(crate) last: usize,
    pub(crate) role: Role,
    pub(crate) is_called: bool,
    /// As in [`Name::Path`], for a path of one segment.
    pub(crate) may_call: bool,
    /// The position of the last segment.
    pub(crate) name: Option<usize>,
}

/// A macro call in the current text.
pub(crate) struct CallAt {
    pub(crate) path: Vec<Word>,
    /// The positions of the first and the last token of the path.
    pub(crate) first: usize,
    pub(crate) last: usize,
    /// The position of the `!`.
    pub(crate) bang: usize,
    pub(crate) args: TokenStream,
    pub(crate) how: Use,
}

impl CallAt {
    fn of(mac: &syn::Macro, how: Use) -> Self {
        let first = start_of_path(None, &mac.path);
        Self {
            path: names_of(&mac.path),
            first,
            last: end_of_path(&mac.path).unwrap_or(first),
            bang: bang_of(mac),
            args: mac.tokens.clone(),
            how,
        }
    }
}

/// A call whose code is known, but is not in the text with the call.
pub(crate) struct CallHere {
    /// The position of its `!`.
    pub(crate) bang: usize,
    pub(crate) how: Use,
    /// What is around it, as far as it is known without the types.
    pub(crate) around: Around,
}

/// What a [`Reader`] is used for.
enum Sink<'r> {
    Names(&'r mut Found<'r>),
    Calls(&'r mut Vec<CallHere>),
}

/// Reads a text, with the code of the calls that stay in it. `types` are those of the text, and
/// `around` is what is known outside of it.
pub(crate) fn read(
    text: &Rc<CodeOfFn>,
    types: Rc<BodyTypes>,
    around: &Around,
    environment: Environment<'_>,
    found: &mut Found<'_>,
) {
    let mut reader = Reader::new(text, types, around, environment, Sink::Names(found));
    reader.root(Use::Value);
}

/// A place in a text, for the code of one call there that is read by itself.
pub(crate) struct Here<'h, 'a> {
    pub(crate) environment: Environment<'a>,
    /// The text, and the one of the body around it, which may be the same.
    pub(crate) text: &'h Rc<CodeOfFn>,
    pub(crate) types: &'h Rc<BodyTypes>,
    pub(crate) body: (&'h Rc<CodeOfFn>, &'h Rc<BodyTypes>),
    pub(crate) scopes: &'h Scopes<'a>,
    pub(crate) owner: Option<&'h Ty>,
    pub(crate) bounds: &'h HashMap<Word, Ty>,
    /// What the text declares, and what its `{`s mean for names.
    pub(crate) members: &'h Members,
    pub(crate) braces: &'h Rc<HashMap<usize, Brace>>,
    /// The macros that the texts of the calls before define.
    pub(crate) defined: &'h AroundMacros,
}

impl<'a> Here<'_, 'a> {
    fn reader<'r>(&self, found: &'r mut Found<'r>) -> Reader<'r, 'a> {
        Reader {
            environment: self.environment,
            sink: Sink::Names(found),
            text: Rc::clone(self.text),
            types: Rc::clone(self.types),
            given: Rc::clone(self.text),
            root: (Rc::clone(self.body.0), Rc::clone(self.body.1)),
            scopes: self.scopes.clone(),
            owner: self.owner.cloned(),
            bounds: self.bounds.clone(),
            members: self.members.clone(),
            braces: Rc::clone(self.braces),
            is_use_known: true,
            args_of: Vec::new(),
            defined: self.defined.clone(),
        }
    }

    /// Reads the code that a call leads to, without its arguments.
    pub(crate) fn read_call<'r>(
        &self,
        mac: &syn::Macro,
        code: &CallCode,
        found: &'r mut Found<'r>,
    ) {
        self.reader(found).read_code(code, bang_of(mac));
    }

    /// Reads these texts of a call that stays.
    pub(crate) fn read_texts<'r, 't>(
        &self,
        texts: impl Iterator<Item = &'t OwnText>,
        found: &'r mut Found<'r>,
    ) {
        let mut reader = self.reader(found);
        texts.for_each(|own| reader.code_text(own));
    }

    /// Reads the arguments of a call as they are written.
    pub(crate) fn read_args<'r>(&self, mac: &syn::Macro, found: &'r mut Found<'r>) {
        self.reader(found)
            .args_as_written(mac, &CallAt::of(mac, Use::Value));
    }
}

/// The calls that stay in the text of a call, whose value is used as `how` tells, in the order of the
/// text.
pub(crate) fn calls_that_stay(
    text: &Rc<CodeOfFn>,
    types: &Rc<BodyTypes>,
    around: &Around,
    how: Use,
    environment: Environment<'_>,
) -> Vec<CallHere> {
    let mut calls = Vec::new();
    let types = Rc::clone(types);
    let sink = Sink::Calls(&mut calls);
    Reader::new(text, types, around, environment, sink).root(how);
    calls
}

/// Walks the syntax tree of a text, and the texts of the calls that stay in it.
pub(crate) struct Reader<'r, 'a> {
    environment: Environment<'a>,
    sink: Sink<'r>,
    /// The text that is read, and its types.
    pub(crate) text: Rc<CodeOfFn>,
    types: Rc<BodyTypes>,
    /// The text that was given.
    given: Rc<CodeOfFn>,
    /// The body, the contract or the declaration around it, or itself.
    root: (Rc<CodeOfFn>, Rc<BodyTypes>),
    /// What is around the current place.
    pub(crate) scopes: Scopes<'a>,
    pub(crate) owner: Option<Ty>,
    pub(crate) bounds: HashMap<Word, Ty>,
    /// The functions and the types that the texts read so far declare.
    members: Members,
    /// What the `{`s of the text mean for names, by their position.
    pub(crate) braces: Rc<HashMap<usize, Brace>>,
    /// Whether it is known how the code around the current place is used.
    is_use_known: bool,
    /// The calls in the text whose arguments are read as they are written, by the position of their
    /// `!`.
    pub(crate) args_of: Vec<usize>,
    /// The macros that the texts of the calls read so far define.
    defined: AroundMacros,
}

impl<'r, 'a> Reader<'r, 'a> {
    fn new(
        text: &Rc<CodeOfFn>,
        types: Rc<BodyTypes>,
        around: &Around,
        environment: Environment<'a>,
        sink: Sink<'r>,
    ) -> Self {
        let Environment {
            symbols,
            module,
            members,
            ..
        } = environment;
        let code = text.code();
        let mut scopes = Scopes::within(symbols, module, code.text(), &around.scopes);
        let mut members = members.clone();
        let braces = members.add_code(&code.root(), &mut scopes);
        Self {
            environment,
            sink,
            text: Rc::clone(text),
            types: Rc::clone(&types),
            given: Rc::clone(text),
            root: (Rc::clone(text), types),
            scopes,
            owner: around.owner.clone(),
            bounds: around.bounds.clone(),
            members,
            braces: Rc::new(braces),
            is_use_known: true,
            args_of: Vec::new(),
            defined: AroundMacros::new(),
        }
    }

    pub(crate) fn module(&self) -> &'a str {
        self.environment.module
    }

    /// The macro of a call in the rules of another one.
    pub(crate) fn definition_of(&self, call: &BodyCall<'_>) -> Option<Rc<Definition>> {
        self.environment.symbols.definition_of(call)
    }

    // ---- what is found ----

    fn report(&mut self, name: Name<'_>, location: Location) {
        let Sink::Names(found) = &mut self.sink else {
            return;
        };
        let context = Context {
            scopes: &self.scopes,
            owner: self.owner.as_ref(),
            bounds: &self.bounds,
            members: &self.members,
            types: &self.types,
            open: self.environment.open,
        };
        found(name, &context, location);
    }

    /// Reports a path that refers to no variable.
    pub(crate) fn report_path(
        &mut self,
        path: &[Word],
        role: Role,
        may_call: bool,
        at: Option<usize>,
        location: Location,
    ) {
        if let Sink::Names(_) = self.sink {
            let name = Name::Path {
                path,
                role,
                resolved: self.scopes.resolve(path, Namespace::Value),
                may_call,
                at,
            };
            self.report(name, location);
        }
    }

    pub(crate) fn report_method(
        &mut self,
        name: &Word,
        ty: Option<Ty>,
        at: Option<usize>,
        location: Location,
    ) {
        self.report(Name::Method { name, ty, at }, location);
    }

    /// Reports the call of a macro that neither the body nor the program defines.
    pub(crate) fn report_macro(&mut self, path: &[Word], at: Option<usize>, location: Location) {
        self.report(Name::Macro { path, at }, location);
    }

    /// The location of a path whose first and last tokens are at these positions of the text.
    fn location(&self, first: usize, last: usize) -> Location {
        Location {
            place: self.text.location(first).place,
            ..self.text.location(last)
        }
    }

    /// Reads a path in an expression.
    pub(crate) fn path(&mut self, path: &[Word], at: &PathAt) {
        let known = self.types.names.get(&at.first);
        let is_variable = path.len() == 1
            && at.role != Role::Makes(Construction::Literal)
            && known.is_some_and(|name| name.certainty().is_variable(at.is_called));
        // The name of an item that the call declares is no use of the item where the call is: there,
        // the code of the call only declares it.
        let mut calls = self.args_of.iter();
        if is_variable || calls.any(|call| self.scopes.is_generated_by(path, *call)) {
            return;
        }
        let role = match self.is_use_known {
            true => at.role,
            false => Role::Unknown,
        };
        let may_call = at.may_call || at.is_called || path.len() > 1;
        let location = self.location(at.first, at.last);
        self.report_path(path, role, may_call, at.name, location);
    }

    /// Reads the name of a method call, which is at this position.
    pub(crate) fn method(&mut self, name: &Word, at: usize) {
        let ty = self.types.receivers.get(&at).cloned();
        let location = self.text.location(at);
        self.report_method(name, ty, Some(at), location);
    }

    // ---- scopes ----

    /// Enters what starts at a `{`. [`Self::leave`] takes what it returns.
    pub(crate) fn enter(&mut self, brace: Option<&Brace>) -> Option<Ty> {
        match brace {
            None => None,
            Some(Brace::Scope(items)) => {
                self.scopes.enter(items, 0);
                None
            }
            Some(Brace::Members(of)) => self.owner.replace(of.clone()),
        }
    }

    pub(crate) fn leave(&mut self, brace: Option<&Brace>, outer: Option<Ty>) {
        match brace {
            None => {}
            Some(Brace::Scope(_)) => self.scopes.leave(),
            Some(Brace::Members(_)) => self.owner = outer,
        }
    }

    /// Adds what blocks in the rules of a macro declare. Returns what their `{`s mean.
    pub(crate) fn add_blocks(&mut self, blocks: &[syn::Block]) -> HashMap<usize, Brace> {
        self.members.add_blocks(blocks, &mut self.scopes)
    }

    fn within(&mut self, brace: syn::token::Brace, read: impl FnOnce(&mut Self)) {
        let braces = Rc::clone(&self.braces);
        let brace = braces.get(&brace.span.open().byte_range().start);
        let outer = self.enter(brace);
        read(self);
        self.leave(brace, outer);
    }

    // ---- texts ----

    /// Reads the whole text, whose value is used as `how` tells.
    fn root(&mut self, how: Use) {
        self.is_use_known = how != Use::Unknown;
        let text = Rc::clone(&self.text);
        match text.code().root() {
            Root::Block(block) => self.visit_block(block),
            Root::Statements(stmts) => self.statements(stmts),
            Root::Value(value) if how == Use::Compared => self.operand(value, false),
            Root::Value(value) => self.value(value),
            Root::Type(ty) => self.visit_type(ty),
            Root::Pattern(pat) => self.visit_pat(pat),
            Root::Impl(items) => items.iter().for_each(|item| self.visit_impl_item(item)),
            Root::Trait(items) => items.iter().for_each(|item| self.visit_trait_item(item)),
            Root::Extern(items) => items.iter().for_each(|item| self.visit_foreign_item(item)),
            Root::Tokens(tokens) => {
                self.is_use_known = false;
                read_tokens(self, tokens.clone());
            }
        }
    }

    /// Reads a text of a call, whose macros are in scope behind it.
    fn code_text(&mut self, own: &OwnText) {
        self.defined
            .extend(macros_of_text(own.code.code(), &own.types));
        self.own_text(own);
    }

    /// Reads a text of a call in the current one.
    fn own_text(&mut self, own: &OwnText) {
        let Environment {
            symbols, module, ..
        } = self.environment;
        let code = own.code.code();
        let scopes = Scopes::within(symbols, module, code.text(), &own.around.scopes);
        let scopes = std::mem::replace(&mut self.scopes, scopes);
        let text = std::mem::replace(&mut self.text, Rc::clone(&own.code));
        let types = std::mem::replace(&mut self.types, Rc::clone(&own.types));
        let owner = std::mem::replace(&mut self.owner, own.around.owner.clone());
        let bounds = std::mem::replace(&mut self.bounds, own.around.bounds.clone());
        let args_of = std::mem::take(&mut self.args_of);
        let is_use_known = self.is_use_known;
        let braces = self.members.add_code(&code.root(), &mut self.scopes);
        let braces = std::mem::replace(&mut self.braces, Rc::new(braces));
        self.root(own.how);
        self.braces = braces;
        self.is_use_known = is_use_known;
        self.args_of = args_of;
        self.bounds = bounds;
        self.owner = owner;
        self.types = types;
        self.text = text;
        self.scopes = scopes;
    }

    /// The text that defines a macro, with its types. One that is not among the macros of the current
    /// text is of the body.
    fn defining(&self, definition: &Definition) -> (&Rc<CodeOfFn>, &Rc<BodyTypes>) {
        match self.text.code().calls().defines(definition.id()) {
            true => (&self.text, &self.types),
            false => (&self.root.0, &self.root.1),
        }
    }

    /// The text that defines a macro of a body.
    pub(crate) fn text_around(&self, definition: &Definition) -> Rc<CodeOfFn> {
        Rc::clone(self.defining(definition).0)
    }

    /// The names and the receivers in the rules of a macro that are known where it is defined.
    pub(crate) fn around_macro(&self, definition: &Definition) -> AroundMacro {
        let mut known = AroundMacro::default();
        match definition.id() {
            MacroId::Program(_) => {}
            MacroId::Body(_) => {
                let types = self.defining(definition).1;
                for (at, there) in definition.positions() {
                    let name = types.names.get(&there);
                    known.names.extend(name.map(|name| (at, *name)));
                    let receiver = types.receivers.get(&there);
                    known.receivers.extend(receiver.map(|ty| (at, ty.clone())));
                }
            }
            id @ MacroId::Generated(_) => {
                known = self.defined.get(id).cloned().unwrap_or_default();
            }
        }
        known
    }

    // ---- macro calls ----

    /// How a value here is used.
    fn here(&self, how: Use) -> Use {
        match self.is_use_known {
            true => how,
            false => Use::Unknown,
        }
    }

    /// Reads the code that a call leads to, without its arguments. Returns whether these count as
    /// they are written.
    pub(crate) fn code_of(&mut self, call: &CallAt) -> bool {
        let text = Rc::clone(&self.text);
        let code = text.code();
        let own = code.calls().at(call.bang);
        let here = |this: &Self| CallHere {
            bang: call.bang,
            how: this.here(call.how),
            around: Around {
                variables: Passed::new(),
                scopes: this.scopes.around(),
                owner: this.owner.clone(),
                bounds: this.bounds.clone(),
                params: Vec::new(),
            },
        };
        // Its code is in one of the texts that `code_of_call` returned for the call in the text that
        // was given. If only the uses are read, that text is made later.
        let is_elsewhere = match self.sink {
            Sink::Names(_) => !Rc::ptr_eq(&text, &self.given),
            Sink::Calls(_) => true,
        };
        if is_elsewhere
            && let Some(own) = own
            && let CodeOfCall::Expanded { .. } = own.code
        {
            let call = here(&*self);
            if let Sink::Calls(calls) = &mut self.sink {
                calls.push(call);
            }
            return !is_certainly_of(own.is_known, own.is_certain);
        }
        let here = here(&*self);
        // What the code of the call is a part of declares: the texts read so far.
        let environment = Environment {
            members: &self.members,
            ..self.environment
        };
        let call_code = match code_of_call(
            &text,
            &self.types,
            &self.root.1,
            here,
            &self.defined,
            environment,
        ) {
            CodeOf::NotCode => return false,
            CodeOf::NotDefined => {
                let location = self.location(call.first, call.last);
                self.report_macro(&call.path, Some(call.last), location);
                return true;
            }
            CodeOf::Call(code) => code,
        };
        self.read_code(&call_code, call.bang);
        call_code.counts_args()
    }

    fn read_code(&mut self, code: &CallCode, bang: usize) {
        code.texts().iter().for_each(|own| self.code_text(own));
        if let Some(rules) = code.rules()
            && let Sink::Names(_) = self.sink
        {
            read_rules(self, rules, bang);
        }
    }

    fn macro_call(&mut self, mac: &syn::Macro, how: Use) {
        let call = CallAt::of(mac, how);
        if self.code_of(&call) {
            self.args_as_written(mac, &call);
        }
    }

    fn args_as_written(&mut self, mac: &syn::Macro, call: &CallAt) {
        let is_use_known = self.is_use_known;
        self.args_of.push(call.bang);
        self.args(mac, call);
        self.args_of.pop();
        self.is_use_known = is_use_known;
    }

    /// Reads the arguments of a macro call as they are written.
    fn args(&mut self, mac: &syn::Macro, call: &CallAt) {
        let name = call.path.last().map_or("", Word::key);
        let is_own = self.text.code().calls().at(call.bang).is_some();
        // The values of `thread_local!` are those of `static`s.
        let statics = match is_own {
            true => Vec::new(),
            false => thread_locals(mac),
        };
        if !statics.is_empty() {
            statics.iter().for_each(|item| self.visit_item_static(item));
            return;
        }
        let kind = self.environment.symbols.kind_of_macro(&BodyCall {
            path: &call.path,
            args: &call.args,
            module: self.module(),
            local: &[],
        });
        let is_standard = !is_own && matches!(kind, MacroKind::Standard);
        // Another macro may use its arguments as patterns.
        self.is_use_known &= is_standard;
        if takes_pattern(name)
            && let Some(Matches { value, pat, guard }) = matches_args(mac)
        {
            self.value(&value);
            self.visit_pat(&pat);
            guard.iter().for_each(|guard| self.visit_expr(guard));
            return;
        }
        let Some(args) = macro_args(name, mac) else {
            read_tokens(self, mac.tokens.clone());
            return;
        };
        let known = std_macro(name).filter(|_| is_standard);
        let compared = known.map_or(0, |known| known.compared);
        for (at, arg) in args.iter().enumerate() {
            if at < compared {
                self.operand(arg, true);
            } else {
                self.value(arg);
            }
        }
    }

    // ---- expressions ----

    fn path_in_expr(&mut self, path: &syn::ExprPath, role: Role, may_call: bool) {
        self.path_of(path.qself.as_ref(), &path.path, role, may_call);
    }

    fn path_of(
        &mut self,
        qself: Option<&syn::QSelf>,
        path: &syn::Path,
        role: Role,
        may_call: bool,
    ) {
        let first = start_of_path(qself, path);
        // `<T as Trait>::NAME` is an item of a trait.
        let is_of_trait = qself.is_some_and(|of| of.as_token.is_some());
        let at = PathAt {
            first,
            last: end_of_path(path).unwrap_or(first),
            role: if is_of_trait { Role::Unknown } else { role },
            is_called: role == Role::Makes(Construction::Call),
            may_call,
            name: path.segments.last().map(|last| {
                let span = last.ident.span();
                span.byte_range().start
            }),
        };
        self.path(&names_with_qself(qself, path), &at);
        // The type arguments may have code of their own.
        if let Some(of) = qself {
            self.visit_type(&of.ty);
        }
        visit::visit_path(self, path);
    }

    /// Reads a value of its own: if it is a path, that may be a function that is called later.
    fn value(&mut self, expr: &Expr) {
        match expr {
            Expr::Path(path) => {
                self.path_in_expr(path, Role::Makes(Construction::Value), true);
            }
            _ => self.visit_expr(expr),
        }
    }

    /// Reads a value that is only compared, such as an operand of `==`. `may_call` is that of a path.
    fn operand(&mut self, expr: &Expr, may_call: bool) {
        match expr {
            Expr::Paren(inner) => {
                self.operand(&inner.expr, may_call);
            }
            Expr::Group(inner) => self.operand(&inner.expr, may_call),
            Expr::Reference(inner) => self.operand(&inner.expr, false),
            Expr::Path(path) => self.path_in_expr(path, Role::Compared, may_call),
            Expr::Macro(call) => self.macro_call(&call.mac, Use::Compared),
            _ => self.visit_expr(expr),
        }
    }

    /// Reads the left side of an assignment: `T { a, .. } = t` destructures, as a pattern does.
    fn assignee(&mut self, expr: &Expr) {
        match expr {
            Expr::Struct(literal) => {
                self.path_of(literal.qself.as_ref(), &literal.path, Role::Unknown, false);
                for field in &literal.fields {
                    self.assignee(&field.expr);
                }
            }
            Expr::Call(call) => {
                self.assignee(&call.func);
                call.args.iter().for_each(|arg| self.assignee(arg));
            }
            Expr::Tuple(parts) => parts.elems.iter().for_each(|part| self.assignee(part)),
            Expr::Array(parts) => parts.elems.iter().for_each(|part| self.assignee(part)),
            Expr::Paren(inner) => self.assignee(&inner.expr),
            Expr::Group(inner) => self.assignee(&inner.expr),
            Expr::Path(path) => self.path_in_expr(path, Role::Unknown, false),
            Expr::Macro(call) => self.macro_call(&call.mac, Use::Unknown),
            // A place, such as `all[at]`: the code in it is run.
            _ => self.visit_expr(expr),
        }
    }

    fn statements(&mut self, stmts: &[Stmt]) {
        for stmt in stmts {
            match stmt {
                Stmt::Local(local) => {
                    self.visit_pat(&local.pat);
                    let Some(init) = &local.init else { continue };
                    match &init.diverge {
                        None => self.value(&init.expr),
                        Some((_, otherwise)) => {
                            self.visit_expr(&init.expr);
                            self.visit_expr(otherwise);
                        }
                    }
                }
                Stmt::Expr(expr, _) => self.value(expr),
                Stmt::Macro(call) => self.macro_call(&call.mac, Use::Value),
                Stmt::Item(item) => self.visit_item(item),
            }
        }
    }
}

/// The position of the first token of a path in an expression: of the `<` in `<T>::new`.
pub(crate) fn start_of_path(qself: Option<&syn::QSelf>, path: &syn::Path) -> usize {
    let first = path.segments.first().map(|first| first.ident.span());
    let start = qself.map(|of| of.lt_token.span).or(first);
    start.map_or(0, |start| start.byte_range().start)
}

/// The position of the last token of a path.
fn end_of_path(path: &syn::Path) -> Option<usize> {
    let last = path.segments.last()?;
    let span = match &last.arguments {
        syn::PathArguments::None => last.ident.span(),
        syn::PathArguments::AngleBracketed(args) => args.gt_token.span,
        syn::PathArguments::Parenthesized(args) => args.paren_token.span.open(),
    };
    Some(span.byte_range().start)
}

impl<'ast> Visit<'ast> for Reader<'_, '_> {
    fn visit_block(&mut self, block: &'ast syn::Block) {
        self.within(block.brace_token, |this| this.statements(&block.stmts));
    }

    fn visit_expr_path(&mut self, path: &'ast syn::ExprPath) {
        self.path_in_expr(path, Role::Makes(Construction::Value), false);
    }

    fn visit_expr_struct(&mut self, expr: &'ast syn::ExprStruct) {
        // Without a value after the `..`, it can only be assigned to.
        if expr.dot2_token.is_some() && expr.rest.is_none() {
            self.assignee(&Expr::Struct(expr.clone()));
            return;
        }
        let role = Role::Makes(Construction::Literal);
        self.path_of(expr.qself.as_ref(), &expr.path, role, false);
        for field in &expr.fields {
            match field.colon_token {
                // `T { make }`
                None => self.value(&field.expr),
                Some(_) => self.visit_expr(&field.expr),
            }
        }
        if let Some(rest) = &expr.rest {
            self.visit_expr(rest);
        }
    }

    fn visit_expr_call(&mut self, call: &'ast syn::ExprCall) {
        let mut func = &*call.func;
        while let Expr::Paren(syn::ExprParen { expr, .. })
        | Expr::Group(syn::ExprGroup { expr, .. }) = func
        {
            func = expr;
        }
        match func {
            Expr::Path(path) => self.path_in_expr(path, Role::Makes(Construction::Call), true),
            // With the `(..)`, which may be that of the code of a macro.
            _ => self.visit_expr(&call.func),
        }
        call.args.iter().for_each(|arg| self.value(arg));
    }

    fn visit_expr_method_call(&mut self, call: &'ast syn::ExprMethodCall) {
        self.visit_expr(&call.receiver);
        let at = call.method.span().byte_range().start;
        self.method(&Word::of(&call.method), at);
        if let Some(generics) = &call.turbofish {
            self.visit_angle_bracketed_generic_arguments(generics);
        }
        call.args.iter().for_each(|arg| self.value(arg));
    }

    fn visit_expr_binary(&mut self, expr: &'ast syn::ExprBinary) {
        use syn::BinOp;
        match expr.op {
            BinOp::Eq(_) | BinOp::Ne(_) => {
                self.operand(&expr.left, false);
                self.operand(&expr.right, false);
            }
            BinOp::AddAssign(_)
            | BinOp::SubAssign(_)
            | BinOp::MulAssign(_)
            | BinOp::DivAssign(_)
            | BinOp::RemAssign(_)
            | BinOp::BitXorAssign(_)
            | BinOp::BitAndAssign(_)
            | BinOp::BitOrAssign(_)
            | BinOp::ShlAssign(_)
            | BinOp::ShrAssign(_) => {
                self.visit_expr(&expr.left);
                self.value(&expr.right);
            }
            _ => visit::visit_expr_binary(self, expr),
        }
    }

    fn visit_expr_assign(&mut self, expr: &'ast syn::ExprAssign) {
        self.assignee(&expr.left);
        self.value(&expr.right);
    }

    fn visit_expr_paren(&mut self, expr: &'ast syn::ExprParen) {
        self.value(&expr.expr);
    }

    fn visit_expr_tuple(&mut self, expr: &'ast syn::ExprTuple) {
        expr.elems.iter().for_each(|part| self.value(part));
    }

    fn visit_expr_array(&mut self, expr: &'ast syn::ExprArray) {
        expr.elems.iter().for_each(|part| self.value(part));
    }

    fn visit_expr_repeat(&mut self, expr: &'ast syn::ExprRepeat) {
        self.value(&expr.expr);
        self.value(&expr.len);
    }

    fn visit_macro(&mut self, call: &'ast syn::Macro) {
        self.macro_call(call, Use::Value);
    }

    fn visit_type_macro(&mut self, ty: &'ast syn::TypeMacro) {
        self.macro_call(&ty.mac, Use::Unknown);
    }

    /// The names in a pattern are not read, but the code of the calls in it is, and that in types,
    /// such as the length in `let x: [u8; N] = ..`.
    fn visit_pat(&mut self, pat: &'ast Pat) {
        match pat {
            Pat::Macro(call) => self.macro_call(&call.mac, Use::Unknown),
            Pat::Const(_) | Pat::Lit(_) | Pat::Path(_) | Pat::Range(_) => {}
            _ => visit::visit_pat(self, pat),
        }
    }

    fn visit_item_const(&mut self, item: &'ast syn::ItemConst) {
        self.visit_type(&item.ty);
        self.value(&item.expr);
    }

    fn visit_item_static(&mut self, item: &'ast syn::ItemStatic) {
        self.visit_type(&item.ty);
        self.value(&item.expr);
    }

    fn visit_impl_item_const(&mut self, item: &'ast syn::ImplItemConst) {
        self.visit_type(&item.ty);
        self.value(&item.expr);
    }

    fn visit_trait_item_const(&mut self, item: &'ast syn::TraitItemConst) {
        self.visit_type(&item.ty);
        if let Some((_, value)) = &item.default {
            self.value(value);
        }
    }

    fn visit_item_macro(&mut self, item: &'ast syn::ItemMacro) {
        // The rules of a `macro_rules!` are read where it is called.
        if item.ident.is_none() {
            self.macro_call(&item.mac, Use::Value);
        }
    }

    fn visit_item_mod(&mut self, item: &'ast syn::ItemMod) {
        if let Some((brace, items)) = &item.content {
            self.within(*brace, |this| {
                items.iter().for_each(|item| this.visit_item(item));
            });
        }
    }

    fn visit_item_impl(&mut self, item: &'ast syn::ItemImpl) {
        self.visit_generics(&item.generics);
        if let Some((_, of, _)) = &item.trait_ {
            self.visit_path(of);
        }
        self.visit_type(&item.self_ty);
        self.within(item.brace_token, |this| {
            let items = item.items.iter();
            items.for_each(|item| this.visit_impl_item(item));
        });
    }

    fn visit_item_trait(&mut self, item: &'ast syn::ItemTrait) {
        self.visit_generics(&item.generics);
        for of in &item.supertraits {
            self.visit_type_param_bound(of);
        }
        self.within(item.brace_token, |this| {
            let items = item.items.iter();
            items.for_each(|item| this.visit_trait_item(item));
        });
    }

    fn visit_attribute(&mut self, _: &'ast syn::Attribute) {}
}
