//! Reads the tokens of a function body or of a contract, and the code of the macros that it calls,
//! and reports each name that refers to no variable to a [`NameVisitor`]. What a name means for a
//! check is decided by the visitor.
//!
//! What a name refers to is looked up by the position of its token:
//!
//! ```text
//! body --parse--> syntax tree --> infer_types --> BodyTypes: which names are variables, and the
//!                      |                          types of the receivers
//!                      +--------> Braces:         which `{` starts a block, a `mod` or an `impl`
//!                                                 --> Members: the functions of each type
//! body --> tokens --> CodeReader: at a `{`, enters its scope; at a name
//!                       a variable     --> nothing
//!                       a path         --> Scopes::resolve --> NameVisitor::path
//!                       a method       --> its receiver type --> NameVisitor::method
//!                       a macro call   --> the rules of the macro, or what it generates, in the
//!                                          scopes of the call
//!                                          no macro of the program --> NameVisitor::unknown_macro
//! ```

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;

use proc_macro2::{Delimiter, Group, Ident, Span, TokenStream, TokenTree};
use syn::visit::{self, Visit};

use crate::domain::body::take_blocks;
use crate::domain::macros::{BodyCall, DEFINITION_LEN, Generated, local_definition};
use crate::domain::scopes::{BlockItems, Namespace, Resolved, Scopes};
use crate::domain::symbols::{Home, Symbols, Ty, is_for_any_type, names_of, names_passed};
use crate::domain::types::{BodyTypes, Certainty, NameUse, Variables};

/// Receives the names that a [`CodeReader`] finds. The rules of a macro may be read more than once,
/// so the same name may be reported again at the same [`Site`].
pub(crate) trait NameVisitor {
    /// A path that is called, or that is used as a value.
    fn path(
        &mut self,
        path: &[String],
        resolved: Resolved,
        is_called: bool,
        context: &Context<'_, '_>,
        site: Site,
    );

    /// A method call. `ty` is the type of the receiver, if it was inferred.
    fn method(&mut self, name: &str, ty: Option<Ty>, members: &Members, site: Site);

    /// A call of a macro that neither the body nor the program defines.
    fn unknown_macro(&mut self, path: &[String], site: Site);

    /// A call of a macro of the program whose code cannot be read.
    fn unreadable_macro(&mut self, path: &[String], site: Site);
}

/// Where a name is.
#[derive(Clone, Copy)]
pub(crate) struct Site {
    pub(crate) place: Place,
    pub(crate) line: usize,
}

/// What holds around a path.
pub(crate) struct Context<'r, 'a> {
    pub(crate) scopes: &'r Scopes<'a>,
    /// The type that `Self` refers to.
    pub(crate) owner: Option<&'r Ty>,
    pub(crate) bounds: &'r HashMap<String, Ty>,
    pub(crate) members: &'r Members,
}

/// The source line of the tokens.
#[derive(Clone, Copy)]
enum Lines {
    /// The text starts on this line.
    From(usize),
    /// Every token counts as this line: the expansion of a macro, at its call.
    At(usize),
}

impl Lines {
    fn of(self, token: &TokenTree) -> usize {
        match self {
            Self::From(first) => first + token.span().start().line - 1,
            Self::At(line) => line,
        }
    }
}

/// What starts at a `{` of a body.
enum Brace {
    /// A block, or a `mod` in the body, with its items.
    Scope(BlockItems),
    /// The members of an `impl` for this type, or of this trait, as written.
    Members(Ty),
}

/// A type as written, by the segments of its path.
pub(crate) fn written(path: Vec<String>) -> Ty {
    let name = path.last().cloned().unwrap_or_default();
    Ty::named(&name).at(Home::Written(path))
}

/// The functions that the `impl`s and the traits of a body declare. Their code is analyzed where it
/// is written.
#[derive(Default)]
pub(crate) struct Members {
    /// The names of the functions of every `impl`, for a type of which it is not known which one of
    /// the body it is.
    pub(crate) names: BTreeSet<String>,
    /// What each type and each trait of the body has, by its [`Home::Body`].
    pub(crate) of: HashMap<Home, Declared>,
    /// What every type has: the `impl<T> Trait for T` of the body.
    pub(crate) of_any: Declared,
}

#[derive(Default)]
pub(crate) struct Declared {
    pub(crate) functions: BTreeSet<String>,
    /// The traits that the type implements, or the supertraits of the trait.
    pub(crate) traits: Vec<Ty>,
    pub(crate) is_trait: bool,
}

/// Reads the `{`s of a text that have a meaning for names, in its macro calls as well, and what the
/// `impl`s and the traits in it declare.
struct Braces<'s, 'a> {
    /// Keyed by the position of the `{`.
    starts: HashMap<usize, Brace>,
    /// The scopes around the current place.
    scopes: &'s mut Scopes<'a>,
    members: &'s mut Members,
}

impl Braces<'_, '_> {
    fn resolved(&self, path: &syn::Path) -> Ty {
        self.scopes.resolve_type(written(names_of(path)), None)
    }

    fn add(&mut self, at: syn::token::Brace, brace: Brace) {
        let at = at.span.open().byte_range().start;
        self.starts.insert(at, brace);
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
        let items = BlockItems::of_block(block);
        self.scopes.enter(&items, 0);
        self.add(block.brace_token, Brace::Scope(items));
        visit::visit_block(self, block);
        self.scopes.leave();
    }

    fn visit_item_mod(&mut self, item: &'ast syn::ItemMod) {
        let Some((brace, items)) = &item.content else {
            return;
        };
        let items = BlockItems::of_module(items);
        self.scopes.enter(&items, 0);
        self.add(*brace, Brace::Scope(items));
        visit::visit_item_mod(self, item);
        self.scopes.leave();
    }

    fn visit_item_impl(&mut self, item: &'ast syn::ItemImpl) {
        let of = Ty::full(&item.self_ty);
        self.add(item.brace_token, Brace::Members(of.clone()));
        let of_trait = item.trait_.as_ref().map(|(_, path, _)| self.resolved(path));
        let functions = item.items.iter().filter_map(|item| match item {
            syn::ImplItem::Fn(item) => Some(item.sig.ident.to_string()),
            _ => None,
        });
        let functions: BTreeSet<String> = functions.collect();
        self.members.names.extend(functions.iter().cloned());
        let of = self.scopes.resolve_type(of, None);
        let declared = if is_for_any_type(item) {
            Some(&mut self.members.of_any)
        } else if let Home::Body { .. } = of.home {
            Some(self.members.of.entry(of.home).or_default())
        } else {
            None
        };
        if let Some(declared) = declared {
            declared.functions.extend(functions);
            declared.traits.extend(of_trait);
        }
        visit::visit_item_impl(self, item);
    }

    fn visit_item_trait(&mut self, item: &'ast syn::ItemTrait) {
        let of = written(vec![item.ident.to_string()]);
        self.add(item.brace_token, Brace::Members(of.clone()));
        let supertraits = item.supertraits.iter().filter_map(|bound| match bound {
            syn::TypeParamBound::Trait(bound) => Some(self.resolved(&bound.path)),
            _ => None,
        });
        let supertraits: Vec<Ty> = supertraits.collect();
        let functions = item.items.iter().filter_map(|item| match item {
            syn::TraitItem::Fn(item) => Some(item.sig.ident.to_string()),
            _ => None,
        });
        let of = self.scopes.resolve_type(of, None);
        let declared = self.members.of.entry(of.home).or_default();
        declared.is_trait = true;
        declared.functions.extend(functions);
        declared.traits.extend(supertraits);
        visit::visit_item_trait(self, item);
    }

    fn visit_macro(&mut self, call: &'ast syn::Macro) {
        self.add_tokens(call.tokens.clone());
    }
}

/// What is known of the text whose tokens are analyzed. The positions are those of this text.
#[derive(Default)]
struct Text {
    /// Tells it from the other texts of this [`CodeReader`].
    id: usize,
    /// For the code of a macro of the program, and for what a call generates: the call in a body or
    /// in a contract that leads to it.
    origin: Option<Place>,
    types: BodyTypes,
    braces: HashMap<usize, Brace>,
    /// The variables in scope in all of the text.
    variables: Variables,
}

impl Text {
    /// How certain it is that a name of one segment refers to a variable, or is no reference to an
    /// item (`None`: it refers to an item).
    fn variable(&self, name: &str, at: usize) -> Option<Certainty> {
        let known = self.types.names.get(&at).map(|name| name.certainty());
        known.or_else(|| self.variables.get(name).copied())
    }

    fn is_variable(&self, name: &str, at: usize, is_called: bool) -> bool {
        let certainty = self.variable(name, at);
        certainty.is_some_and(|certainty| certainty.is_variable(is_called))
    }
}

/// A `macro_rules!` of a body. As in rustc, the items that its rules name are resolved where it is
/// called, and the variables where it is defined.
struct LocalMacro {
    name: String,
    rules: TokenStream,
    /// `None`: another macro generates it, and its rules are analyzed where it is defined.
    source: Option<Source>,
}

/// Code of a macro, with what holds in it wherever the macro is called.
struct Source {
    /// Tells the macro from the others of this [`CodeReader`].
    id: usize,
    text: Rc<Text>,
    owner: Option<Ty>,
    bounds: HashMap<String, Ty>,
    lines: Lines,
}

/// The rules of a macro of the program, as a text of its own.
struct ProgramMacro {
    rules: TokenStream,
    blocks: Vec<syn::Block>,
    source: Source,
}

/// A macro call among the tokens of the current text.
struct MacroCall<'t> {
    path: &'t [String],
    args: TokenStream,
    /// The variables that the arguments may name.
    given: Variables,
    /// Of the first name of the path.
    span: Span,
    line: usize,
    /// Whether it is a call of a metavariable: `$name!(..)`.
    is_of_metavariable: bool,
}

/// The [id](Text::id) of a text, and a position in it.
pub(crate) type Place = (usize, usize);

/// The number of times that the rules of macros are analyzed for one call in a body. Beyond it, the
/// rules of each macro are analyzed in the scopes of only one more of its calls.
const MAX_ANALYZED: usize = 256;

/// Reads a body and its contracts as tokens, so that no form of expression and no argument of a
/// macro is missed.
pub(crate) struct CodeReader<'a, V> {
    symbols: &'a Symbols,
    module: &'a str,
    /// The type that `Self` refers to.
    owner: Option<Ty>,
    /// The scopes of the body around the current token.
    scopes: Scopes<'a>,
    bounds: HashMap<String, Ty>,
    members: Members,
    text: Rc<Text>,
    /// The number of ids given to a [`Text`] or a [`Source`].
    ids: usize,
    /// The macros of the body in scope. The last one of a name shadows the others.
    local: Vec<Rc<LocalMacro>>,
    /// Whether the tokens are the code of a macro: a call there is not expanded, and all the rules
    /// of its macro are analyzed.
    in_macro: bool,
    /// The macros of the program, each by the [origin](Text::origin) of its text and by its path.
    macros: BTreeMap<(Place, Vec<String>), Rc<ProgramMacro>>,
    /// The macros whose rules were analyzed for the current call outside the code of any macro,
    /// each with the [scopes](Scopes::marks) in which they were.
    analyzed: BTreeSet<(usize, Vec<usize>)>,
    visitor: V,
}

impl<'a, V: NameVisitor> CodeReader<'a, V> {
    /// A reader of code in `module`, where `Self` refers to `owner`.
    pub(crate) fn new(
        symbols: &'a Symbols,
        module: &'a str,
        owner: Option<Ty>,
        bounds: HashMap<String, Ty>,
        visitor: V,
    ) -> Self {
        Self {
            symbols,
            module,
            owner,
            scopes: Scopes::new(symbols, module),
            bounds,
            members: Members::default(),
            text: Rc::default(),
            ids: 0,
            local: Vec::new(),
            in_macro: false,
            macros: BTreeMap::new(),
            analyzed: BTreeSet::new(),
            visitor,
        }
    }

    /// Reads a function body that starts on `line`. `blocks` has its syntax tree, or nothing if it
    /// cannot be parsed.
    pub(crate) fn body(
        &mut self,
        tokens: TokenStream,
        blocks: &[syn::Block],
        types: BodyTypes,
        line: usize,
    ) {
        let braces = self.braces_of(blocks);
        self.text = Rc::new(Text {
            id: self.new_id(),
            origin: None,
            types,
            braces,
            variables: Variables::new(),
        });
        self.tokens(tokens, Lines::From(line));
    }

    /// Reads a contract on `line`: a text of its own, in which only `variables` are in scope.
    pub(crate) fn contract(&mut self, tokens: TokenStream, variables: Variables, line: usize) {
        self.text = Rc::new(Text {
            id: self.new_id(),
            variables,
            ..Text::default()
        });
        self.tokens(tokens, Lines::At(line));
    }

    /// Returns the visitor, with what it has gathered.
    pub(crate) fn into_visitor(self) -> V {
        self.visitor
    }

    fn new_id(&mut self) -> usize {
        self.ids += 1;
        self.ids
    }

    /// The `{`s of a text with these blocks. What the blocks declare is added to the members.
    fn braces_of(&mut self, blocks: &[syn::Block]) -> HashMap<usize, Brace> {
        let mut braces = Braces {
            starts: HashMap::new(),
            scopes: &mut self.scopes,
            members: &mut self.members,
        };
        for block in blocks {
            braces.visit_block(block);
        }
        braces.starts
    }

    /// This position of the current text.
    fn site(&self, at: usize, line: usize) -> Site {
        let place = (self.text.id, at);
        Site { place, line }
    }

    fn tokens(&mut self, tokens: TokenStream, lines: Lines) {
        let tokens: Vec<TokenTree> = tokens.into_iter().collect();
        let mut at = 0;
        while at < tokens.len() {
            if let Some((name, rules)) = local_definition(&tokens[at..]) {
                self.define(name, rules, lines);
                at += DEFINITION_LEN;
                continue;
            }
            let (path, end) = match &tokens[at] {
                TokenTree::Group(group) => {
                    let macros = self.local.len();
                    self.group(group, lines);
                    // A `macro_rules!` ends with the `{ .. }` around it. The braces of a macro call
                    // are none around the code that it generates.
                    let is_call = is_punct(at.checked_sub(1).map(|before| &tokens[before]), '!');
                    if group.delimiter() == Delimiter::Brace && !is_call {
                        self.local.truncate(macros);
                    }
                    at += 1;
                    continue;
                }
                TokenTree::Ident(ident) if ident == "use" => {
                    let rest = tokens[at..].iter();
                    at += rest.take_while(|token| !is_punct(Some(token), ';')).count();
                    continue;
                }
                TokenTree::Ident(_) => read_path(&tokens, at),
                // `<Vec<u64>>::new`, in a position where `<` cannot be a comparison.
                TokenTree::Punct(p) if p.as_char() == '<' && starts_value(&tokens, at) => {
                    read_path(&tokens, at)
                }
                _ => {
                    at += 1;
                    continue;
                }
            };
            self.path(&tokens, at, &path, end, lines);
            // Only types appear between `<` and `>`.
            at = end.max(at + 1);
        }
    }

    /// Analyzes the tokens of a group, in the scope that starts at its `{`.
    fn group(&mut self, group: &Group, lines: Lines) {
        let at = group.span_open().byte_range().start;
        let text = Rc::clone(&self.text);
        let brace = text.braces.get(&at);
        match brace.filter(|_| group.delimiter() == Delimiter::Brace) {
            None => self.tokens(group.stream(), lines),
            Some(Brace::Scope(items)) => {
                self.scopes.enter(items, 0);
                self.tokens(group.stream(), lines);
                self.scopes.leave();
            }
            Some(Brace::Members(of)) => {
                let owner = self.owner.as_ref().map(|owner| owner.name.as_str());
                let of = self.scopes.resolve_type(of.clone(), owner);
                let outer = self.owner.replace(of);
                self.tokens(group.stream(), lines);
                self.owner = outer;
            }
        }
    }

    fn path(&mut self, tokens: &[TokenTree], at: usize, path: &[String], end: usize, lines: Lines) {
        let Some(last) = path.last() else { return };
        let place = tokens[at].span().byte_range().start;
        let line = lines.of(&tokens[end - 1]);
        let site = self.site(place, line);
        let is_called = matches!(tokens.get(end), Some(TokenTree::Group(group)) if group.delimiter() == Delimiter::Parenthesis);
        let before = at.checked_sub(1).map(|before| &tokens[before]);
        if is_punct(before, '.') && !is_punct(at.checked_sub(2).map(|before| &tokens[before]), '.')
        {
            if is_called {
                let ty = self.text.types.receivers.get(&place).cloned();
                self.visitor.method(last, ty, &self.members, site);
            }
            return;
        }
        if let Some(bang) = tokens.get(end)
            && is_punct(Some(bang), '!')
            && !is_punct(tokens.get(end + 1), '=')
        {
            let args = match tokens.get(end + 1) {
                Some(TokenTree::Group(args)) => args.stream(),
                _ => TokenStream::new(),
            };
            let given = self.text.types.given.get(&bang.span().byte_range().start);
            let given = given.unwrap_or(&self.text.variables).clone();
            let is_crate = path.first().is_some_and(|first| first == "crate");
            self.macro_call(&MacroCall {
                path,
                args,
                given,
                span: tokens[at].span(),
                line,
                is_of_metavariable: is_punct(before, '$') && !is_crate,
            });
            return;
        }
        // `fn name(..)` in a body is not a call.
        if matches!(before, Some(TokenTree::Ident(before)) if before == "fn") {
            return;
        }
        // A function passed as a value may be called by the code that receives it.
        let is_value = |token: Option<&TokenTree>| match token {
            None => true,
            Some(TokenTree::Punct(p)) => matches!(p.as_char(), ',' | '=' | ';'),
            Some(_) => false,
        };
        let is_reference =
            path.len() > 1 || is_called || (is_value(before) && is_value(tokens.get(end)));
        if !is_reference || path.len() == 1 && self.text.is_variable(last, place, is_called) {
            return;
        }
        let resolved = self.scopes.resolve(path, Namespace::Value);
        let context = Context {
            scopes: &self.scopes,
            owner: self.owner.as_ref(),
            bounds: &self.bounds,
            members: &self.members,
        };
        self.visitor.path(path, resolved, is_called, &context, site);
    }

    /// Adds a macro of the body, whose rules are analyzed at each call of it. Which macro a call in
    /// the code of another macro refers to is not always known, so the rules of one that is defined
    /// there are analyzed here.
    fn define(&mut self, name: String, rules: TokenStream, lines: Lines) {
        let source = if self.in_macro {
            self.tokens(rules.clone(), lines);
            None
        } else {
            Some(Source {
                id: self.new_id(),
                text: Rc::clone(&self.text),
                owner: self.owner.clone(),
                bounds: self.bounds.clone(),
                lines,
            })
        };
        self.local.push(Rc::new(LocalMacro {
            name,
            rules,
            source,
        }));
    }

    /// Analyzes what a macro call does. Its arguments are analyzed with the rest of the tokens.
    fn macro_call(&mut self, call: &MacroCall<'_>) {
        if self.in_macro {
            self.rules_of_call(call);
            return;
        }
        // What it generates, if that may depend on a `#[cfg(..)]`, or else all its rules.
        let code = self.symbols.code_of_call(&BodyCall {
            path: call.path,
            args: &call.args,
            module: self.module,
            local: &local_macros(&self.local),
        });
        // Kept until `analyzed` is cleared, which tells the scopes in them by their address.
        let mut sources = Vec::new();
        match code {
            Some(code) => {
                for one in code {
                    sources.extend(self.generated(call, one));
                }
            }
            None => self.rules_of_call(call),
        }
        self.analyzed.clear();
        drop(sources);
    }

    /// Analyzes the rules of the macro that a call names.
    fn rules_of_call(&mut self, call: &MacroCall<'_>) {
        if call.is_of_metavariable {
            // It may be any macro of the body.
            for one in self.local.clone() {
                self.rules_of_local(&one);
            }
        }
        let mut local = self.local.iter().rev();
        let own = local.find(|one| matches!(call.path, [only] if *only == one.name));
        if let Some(own) = own.cloned() {
            self.rules_of_local(&own);
        } else if let Some(rules) = self.symbols.macro_rules(call.path, self.module) {
            let Some(one) = self.program_macro(call, rules) else {
                self.unreadable(call);
                return;
            };
            if self.is_to_analyze(one.source.id) {
                // What its `impl`s are for depends on the scopes around the call.
                self.braces_of(&one.blocks);
                self.code_of_macro(one.rules.clone(), &one.source);
            }
        } else {
            let site = self.site_of(call);
            self.visitor.unknown_macro(call.path, site);
        }
    }

    fn rules_of_local(&mut self, one: &LocalMacro) {
        if let Some(source) = &one.source
            && self.is_to_analyze(source.id)
        {
            self.code_of_macro(one.rules.clone(), source);
        }
    }

    /// Whether the rules of this macro are still to be analyzed in the current scopes: in equal
    /// ones, they mean the same. So a macro that calls itself, and one that is called many times,
    /// come to an end.
    fn is_to_analyze(&mut self, id: usize) -> bool {
        let marks = if self.analyzed.len() < MAX_ANALYZED {
            self.scopes.marks()
        } else {
            Vec::new()
        };
        self.analyzed.insert((id, marks))
    }

    fn site_of(&self, call: &MacroCall<'_>) -> Site {
        self.site(call.span.byte_range().start, call.line)
    }

    /// The [origin](Text::origin) of the code that a call in the current text leads to.
    fn origin_of(&self, call: &MacroCall<'_>) -> Place {
        self.text.origin.unwrap_or(self.site_of(call).place)
    }

    /// The rules of the macro of the program that a call names.
    fn program_macro(
        &mut self,
        call: &MacroCall<'_>,
        rules: &TokenStream,
    ) -> Option<Rc<ProgramMacro>> {
        let key = (self.origin_of(call), call.path.to_vec());
        if let Some(known) = self.macros.get(&key) {
            return Some(Rc::clone(known));
        }
        let rules = as_text(rules)?;
        let mut blocks = Vec::new();
        take_blocks(rules.clone(), &mut blocks);
        let source = self.source_of(call, &blocks, BTreeMap::new());
        let one = Rc::new(ProgramMacro {
            rules,
            blocks,
            source,
        });
        self.macros.insert(key, Rc::clone(&one));
        Some(one)
    }

    /// Reports a call of a macro whose code cannot be read.
    fn unreadable(&mut self, call: &MacroCall<'_>) {
        let site = self.site_of(call);
        self.visitor.unreadable_macro(call.path, site);
    }

    /// A text of its own with these blocks, to which a call leads. Only `names` are variables.
    fn source_of(
        &mut self,
        call: &MacroCall<'_>,
        blocks: &[syn::Block],
        names: BTreeMap<usize, NameUse>,
    ) -> Source {
        let id = self.new_id();
        Source {
            id,
            text: Rc::new(Text {
                id,
                origin: Some(self.origin_of(call)),
                types: BodyTypes::of_names(names),
                braces: self.braces_of(blocks),
                variables: Variables::new(),
            }),
            owner: None,
            bounds: HashMap::new(),
            lines: Lines::At(call.line),
        }
    }

    /// Analyzes a piece of the code that a call generates. A token from the current text is a
    /// variable if it is one there: an argument, or a name in the rules of a macro of the body. A
    /// name in the rules of a macro of the program is taken for a variable that is passed to it by
    /// the same name. Returns what the scopes in the piece belong to.
    fn generated(&mut self, call: &MacroCall<'_>, piece: Generated) -> Option<Source> {
        let passed = names_passed(&call.args, &piece);
        let Some(code) = as_text(&piece.code) else {
            self.unreadable(call);
            return None;
        };
        let (mut before, mut after) = (Vec::new(), Vec::new());
        ident_tokens(piece.code, &mut before);
        ident_tokens(code.clone(), &mut after);
        let names = before.into_iter().zip(after).filter_map(|(from, to)| {
            let name = from.to_string();
            // Spans of different texts cannot be joined.
            let certainty = if call.span.join(from.span()).is_some() {
                self.text.variable(&name, from.span().byte_range().start)
            } else {
                let given = call.given.get(&name).copied();
                given.filter(|_| passed.contains(&name))
            };
            let at = to.span().byte_range().start;
            Some((at, NameUse::Variable(certainty?)))
        });
        let names = names.collect();
        let mut blocks = Vec::new();
        take_blocks(code.clone(), &mut blocks);
        let source = self.source_of(call, &blocks, names);
        self.code_of_macro(code, &source);
        Some(source)
    }

    /// Analyzes the code of a macro. The items that it names are resolved in the current scopes.
    fn code_of_macro(&mut self, code: TokenStream, source: &Source) {
        let text = std::mem::replace(&mut self.text, Rc::clone(&source.text));
        let owner = std::mem::replace(&mut self.owner, source.owner.clone());
        let bounds = std::mem::replace(&mut self.bounds, source.bounds.clone());
        let in_macro = std::mem::replace(&mut self.in_macro, true);
        let macros = self.local.len();
        self.tokens(code, source.lines);
        self.local.truncate(macros);
        self.text = text;
        self.owner = owner;
        self.bounds = bounds;
        self.in_macro = in_macro;
    }
}

/// The macros of a body, as [`BodyCall`] takes them.
fn local_macros(all: &[Rc<LocalMacro>]) -> Vec<(&str, &TokenStream)> {
    let all = all.iter();
    all.map(|one| (one.name.as_str(), &one.rules)).collect()
}

/// The code of a macro as a text of its own. Tokens of the rules or of the arguments may be in it
/// more than once: here, each has a position of its own.
///
/// `None`, if the text cannot be read, is not expected. Written as text, tokens that were read from
/// a text are separated as they were there. Only the expansion of a macro puts others next to one
/// another, and it separates a `/` from what follows, which could start a comment.
fn as_text(code: &TokenStream) -> Option<TokenStream> {
    code.to_string().parse().ok()
}

/// Collects the identifiers among some tokens, in order.
fn ident_tokens(tokens: TokenStream, idents: &mut Vec<Ident>) {
    for token in tokens {
        match token {
            TokenTree::Group(group) => ident_tokens(group.stream(), idents),
            TokenTree::Ident(ident) => idents.push(ident),
            _ => {}
        }
    }
}

pub(crate) fn is_punct(token: Option<&TokenTree>, ch: char) -> bool {
    matches!(token, Some(TokenTree::Punct(p)) if p.as_char() == ch)
}

/// Whether an expression can start here: after a value, `<` is a comparison.
fn starts_value(tokens: &[TokenTree], at: usize) -> bool {
    match at.checked_sub(1).map(|before| &tokens[before]) {
        None => true,
        Some(TokenTree::Punct(p)) => !matches!(p.as_char(), ':' | '<' | '?'),
        Some(TokenTree::Ident(ident)) => {
            matches!(
                ident.to_string().as_str(),
                "return" | "in" | "if" | "match" | "while" | "break" | "else"
            )
        }
        Some(TokenTree::Group(group)) => group.delimiter() == Delimiter::Brace,
        Some(TokenTree::Literal(_)) => false,
    }
}

/// The segments of a path and the index where it ends: `a::b::<T>::c`, and `<a::T<U> as Trait>::c`
/// as `T::c`.
fn read_path(tokens: &[TokenTree], from: usize) -> (Vec<String>, usize) {
    let mut path = Vec::new();
    let mut at = from;
    if is_punct(tokens.get(at), '<') {
        let end = skip_angles(tokens, at);
        while let Some(TokenTree::Punct(p)) = tokens.get(at) {
            if !matches!(p.as_char(), '<' | '&') {
                break;
            }
            at += 1;
        }
        if let Some(TokenTree::Ident(_)) = tokens.get(at) {
            path = read_path(tokens, at).0;
        } else {
            // `<[T]>::to_vec`
            path.push("_".to_string());
        }
        at = end;
    } else if let Some(TokenTree::Ident(ident)) = tokens.get(at) {
        path.push(ident.to_string());
        at += 1;
    }
    while is_punct(tokens.get(at), ':') && is_punct(tokens.get(at + 1), ':') {
        match tokens.get(at + 2) {
            Some(TokenTree::Ident(ident)) => {
                path.push(ident.to_string());
                at += 3;
            }
            Some(TokenTree::Punct(p)) if p.as_char() == '<' => at = skip_angles(tokens, at + 2),
            _ => break,
        }
    }
    (path, at)
}

/// The index after the `>` that closes the `<` at `from`.
fn skip_angles(tokens: &[TokenTree], from: usize) -> usize {
    let mut depth = 0usize;
    for (at, token) in tokens.iter().enumerate().skip(from) {
        if is_punct(Some(token), '<') {
            depth += 1;
        } else if is_punct(Some(token), '>') && !is_punct(tokens.get(at.wrapping_sub(1)), '-') {
            depth -= 1;
            if depth == 0 {
                return at + 1;
            }
        }
    }
    tokens.len()
}
