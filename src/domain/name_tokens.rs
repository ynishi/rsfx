//! Finds the names among tokens, for code that has no syntax tree. [`names`](crate::domain::names)
//! reads all other code.
//!
//! ```text
//! arguments that cannot be parsed, and the code
//! of a call that cannot be parsed in any place    --> read_tokens --> next_at --> the names
//! a call that cannot be expanded                  --> read_rules ---> next_at --> the names
//!                                                       ^                 |
//!                                                       +-- a macro that the rules call
//! ```
//!
//! What a name is used for is not known there, so its [`Role`] is unknown. Whether a path may be
//! called is told by the tokens beside it.
//!
//! ## The rules of a macro
//!
//! Which of the rules applies is not known, so all of them are read, and those of the macros that
//! they call. The items that the rules name are resolved in the scopes of the call. A name in the
//! rules of a macro of the body refers to a variable if it does where the macro is defined.
//!
//! The rules of a macro are read again in other scopes. If that is more than [`MAX_READ`] times for
//! one call, the rules of each macro are read in the scopes of only one more of its calls.

use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

use proc_macro2::{Delimiter, Group, Ident, TokenStream, TokenTree};

use crate::domain::body::take_blocks;
use crate::domain::call_code::{MAX_READ, RulesOfCall};
use crate::domain::expanded_body::{Location, start_of};
use crate::domain::generated_items::CodeText;
use crate::domain::macros::{
    BodyCall, DEFINITION_LEN, Definition, MacroId, Source, ends_definitions, local_definition,
};
use crate::domain::members::{Brace, is_punct};
use crate::domain::names::{CallAt, PathAt, Reader, Role, Use};
use crate::domain::symbols::Ty;
use crate::domain::types::AroundMacro;
use crate::domain::word::Word;

// ---- what is next ----

/// What is next among some tokens.
pub(crate) enum Next<'t> {
    /// `macro_rules! name { rules }`
    Definition(&'t Ident, TokenStream),
    Group(&'t Group),
    Name(NameInTokens),
    /// Nothing that is read, up to this index.
    Skipped(usize),
}

/// A name or a path among some tokens.
pub(crate) struct NameInTokens {
    pub(crate) path: Vec<Word>,
    /// The index after it.
    pub(crate) end: usize,
    pub(crate) kind: NameKind,
    /// The position of the identifier of its last segment (`None`: it has none).
    pub(crate) name: Option<usize>,
}

pub(crate) enum NameKind {
    Method,
    Macro,
    /// `may_call` is false for a name of one segment that is neither called nor a value of its own,
    /// such as an operand or the name of a type: a function of that name is not called there.
    Path {
        is_called: bool,
        may_call: bool,
    },
    /// It refers to nothing: a field, a lifetime, or the name of a function that is declared.
    Other,
}

pub(crate) fn next_at(tokens: &[TokenTree], at: usize) -> Next<'_> {
    if let Some((name, rules)) = local_definition(&tokens[at..]) {
        return Next::Definition(name, rules);
    }
    let before = |count: usize| at.checked_sub(count).and_then(|at| tokens.get(at));
    match &tokens[at] {
        TokenTree::Group(group) => return Next::Group(group),
        TokenTree::Ident(ident) if ident == "use" => {
            let rest = tokens[at..].iter();
            let len = rest.take_while(|token| !is_punct(Some(token), ';')).count();
            return Next::Skipped(at + len);
        }
        // `static NAME: ..` declares the name.
        TokenTree::Ident(ident) if ident == "static" && !is_punct(before(1), '\'') => {
            let is_mut =
                matches!(tokens.get(at + 1), Some(TokenTree::Ident(word)) if word == "mut");
            let name = at + 1 + usize::from(is_mut);
            let is_declared = matches!(tokens.get(name), Some(TokenTree::Ident(_)))
                && is_punct(tokens.get(name + 1), ':');
            return Next::Skipped(if is_declared { name + 1 } else { at + 1 });
        }
        TokenTree::Ident(_) => {}
        // `<Vec<u64>>::new`, in a position where `<` cannot be a comparison.
        TokenTree::Punct(p) if p.as_char() == '<' && starts_value(tokens, at) => {}
        _ => return Next::Skipped(at + 1),
    }
    let (path, end, name) = read_path(tokens, at);
    // Only types appear between `<` and `>`.
    let end = end.max(at + 1);
    if path.is_empty() {
        return Next::Skipped(end);
    }
    let behind = tokens.get(end);
    let is_called = matches!(behind, Some(TokenTree::Group(group)) if group.delimiter() == Delimiter::Parenthesis);
    let kind = if is_punct(before(1), '.') && !is_punct(before(2), '.') {
        match is_called {
            true => NameKind::Method,
            false => NameKind::Other,
        }
    } else if is_punct(before(1), '\'') {
        NameKind::Other
    } else if is_punct(behind, '!') && !is_punct(tokens.get(end + 1), '=') {
        NameKind::Macro
    } else if matches!(before(1), Some(TokenTree::Ident(word)) if word == "fn") {
        // `fn name(..)` in a body is not a call.
        NameKind::Other
    } else {
        // A function passed as a value may be called by the code that receives it.
        let is_value = |token: Option<&TokenTree>| match token {
            None => true,
            Some(TokenTree::Punct(p)) => matches!(p.as_char(), ',' | '=' | ';'),
            Some(_) => false,
        };
        let may_call = path.len() > 1 || is_called || (is_value(before(1)) && is_value(behind));
        NameKind::Path {
            is_called,
            may_call,
        }
    };
    Next::Name(NameInTokens {
        path,
        end,
        kind,
        name,
    })
}

/// The arguments of the macro call whose path ends before the index `end`.
pub(crate) fn args_after(tokens: &[TokenTree], end: usize) -> TokenStream {
    match tokens.get(end + 1) {
        Some(TokenTree::Group(args)) => args.stream(),
        _ => TokenStream::new(),
    }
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

/// The segments of a path, the index where it ends and the position of its last identifier:
/// `a::b::<T>::c`, and `<a::T<U> as Trait>::c` as `T::c`.
fn read_path(tokens: &[TokenTree], from: usize) -> (Vec<Word>, usize, Option<usize>) {
    let mut path = Vec::new();
    let mut name = None;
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
            (path, _, name) = read_path(tokens, at);
        } else {
            // `<[T]>::to_vec`
            path.push(Word::from_source("_"));
        }
        at = end;
    } else if let Some(token @ TokenTree::Ident(ident)) = tokens.get(at) {
        path.push(Word::of(ident));
        name = Some(start_of(token));
        at += 1;
    }
    while is_punct(tokens.get(at), ':') && is_punct(tokens.get(at + 1), ':') {
        match tokens.get(at + 2) {
            Some(token @ TokenTree::Ident(ident)) => {
                path.push(Word::of(ident));
                name = Some(start_of(token));
                at += 3;
            }
            Some(TokenTree::Punct(p)) if p.as_char() == '<' => at = skip_angles(tokens, at + 2),
            _ => break,
        }
    }
    (path, at, name)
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

// ---- the tokens of a text ----

/// Reads tokens of the current text of `reader`.
pub(crate) fn read_tokens(reader: &mut Reader<'_, '_>, tokens: TokenStream) {
    let tokens: Vec<TokenTree> = tokens.into_iter().collect();
    let mut at = 0;
    while at < tokens.len() {
        at = match next_at(&tokens, at) {
            // The rules are read where the macro is called.
            Next::Definition(..) => at + DEFINITION_LEN,
            Next::Group(group) => {
                read_group(reader, group);
                at + 1
            }
            Next::Skipped(end) => end,
            Next::Name(name) => read_name(reader, &tokens, at, name),
        };
    }
}

/// Reads the tokens of a group, in the scope that starts at its `{`.
fn read_group(reader: &mut Reader<'_, '_>, group: &Group) {
    let braces = Rc::clone(&reader.braces);
    let brace = brace_of(&braces, group);
    let outer = reader.enter(brace);
    read_tokens(reader, group.stream());
    reader.leave(brace, outer);
}

/// What starts at the `{` of a group (`None`: nothing that has a meaning for names).
fn brace_of<'b>(braces: &'b HashMap<usize, Brace>, group: &Group) -> Option<&'b Brace> {
    let at = group.span_open().byte_range().start;
    let brace = braces.get(&at);
    brace.filter(|_| group.delimiter() == Delimiter::Brace)
}

/// Reads a name at the index `at`. Returns the index at which to continue.
fn read_name(
    reader: &mut Reader<'_, '_>,
    tokens: &[TokenTree],
    at: usize,
    name: NameInTokens,
) -> usize {
    let NameInTokens {
        path,
        end,
        kind,
        name,
    } = name;
    let first = start_of(&tokens[at]);
    let last = start_of(&tokens[end - 1]);
    match kind {
        NameKind::Other => {}
        NameKind::Method => {
            if let Some(last) = path.last() {
                reader.method(last, first);
            }
        }
        NameKind::Path {
            is_called,
            may_call,
        } => {
            let at = PathAt {
                first,
                last,
                role: Role::Unknown,
                is_called,
                may_call,
                name,
            };
            reader.path(&path, &at);
        }
        NameKind::Macro => {
            let call = CallAt {
                path,
                first,
                last,
                bang: tokens.get(end).map_or(first, start_of),
                args: args_after(tokens, end),
                how: Use::Unknown,
            };
            let counts_args = reader.code_of(&call);
            if let Some(TokenTree::Group(args)) = tokens.get(end + 1) {
                if counts_args {
                    reader.args_of.push(call.bang);
                    read_group(reader, args);
                    reader.args_of.pop();
                }
                return end + 2;
            }
        }
    }
    end
}

// ---- the rules of a macro ----

/// A scope in the rules of a macro: the macro, and the position of its `{` there. Each time that the
/// rules are read, it declares the same.
type ScopeInRules = (MacroId, usize);

/// Reads all the rules of the macro of a call that cannot be expanded. Its `!` is at `bang` in the
/// current text of `reader`.
pub(crate) fn read_rules(reader: &mut Reader<'_, '_>, rules: &RulesOfCall, bang: usize) {
    let owner = reader.owner.clone();
    let bounds = reader.bounds.clone();
    let mut reading = RulesReader {
        location: reader
            .text
            .location_in_rules(bang, rules.definition.name().written(), 0, 0),
        reader,
        bang,
        name: rules.definition.name().written().to_string(),
        local: rules.local.clone(),
        owner,
        bounds,
        read: BTreeSet::new(),
        in_rules: Vec::new(),
        open: Vec::new(),
    };
    reading.rules(&rules.definition);
}

struct RulesReader<'x, 'r, 'a> {
    reader: &'x mut Reader<'r, 'a>,
    /// The position of the `!` of the call in the text, and the name of its macro.
    bang: usize,
    name: String,
    /// The line and the macro to name for everything in the rules.
    location: Location,
    /// The macros in scope that are none of the program. The last one of a name shadows the others.
    local: Vec<Rc<Definition>>,
    /// Those around the call.
    owner: Option<Ty>,
    bounds: HashMap<Word, Ty>,
    /// The rules that were read: the macro, and the scopes around it, those in rules apart.
    read: BTreeSet<(MacroId, Vec<ScopeInRules>, Vec<usize>)>,
    /// The scopes around the current token that are in the rules of macros, which are the innermost
    /// ones: `None` for one that declares nothing.
    in_rules: Vec<Option<ScopeInRules>>,
    /// The macros around the current token.
    open: Vec<MacroId>,
}

/// The rules of a macro, as a text.
struct TextOfRules {
    definition: Rc<Definition>,
    /// The names and the receivers that are known where the macro is defined.
    around: AroundMacro,
    braces: HashMap<usize, Brace>,
}

impl RulesReader<'_, '_, '_> {
    /// Whether the rules of a macro are still to be read in the current scopes: in equal ones, they
    /// mean the same. The scopes in rules are told apart by where they are written, as they are
    /// entered anew with each reading of the rules: so a macro that calls itself in a block with an
    /// item comes to an end, too.
    fn is_to_read(&mut self, id: &MacroId) -> bool {
        let (mut in_rules, mut marks) = (Vec::new(), Vec::new());
        if self.read.len() < MAX_READ {
            // Of a scope that is entered more than once, only the innermost one matters, as in
            // `ScopesAround::marks`.
            for scope in self.in_rules.iter().rev().flatten() {
                if !in_rules.contains(scope) {
                    in_rules.push(scope.clone());
                }
            }
            // A macro whose rules are being read leads to itself, in any order of its blocks, which
            // are too many to read. What each of the blocks declares is seen without the others.
            if self.open.contains(id) {
                in_rules.truncate(1);
            }
            let scopes = &self.reader.scopes;
            let around = scopes.depth() - self.in_rules.len();
            marks = scopes.marks_among(|scope| scope < around);
        }
        self.read.insert((id.clone(), in_rules, marks))
    }

    fn rules(&mut self, definition: &Rc<Definition>) {
        if !self.is_to_read(definition.id()) {
            return;
        }
        let around = self.reader.around_macro(definition);
        // What its `impl`s are for depends on the scopes around the call.
        let mut blocks = Vec::new();
        take_blocks(definition.plain.clone(), &mut blocks);
        let code = CodeText::Rules(Rc::clone(definition));
        let outer = self.reader.scopes.in_text(code);
        let text = TextOfRules {
            definition: Rc::clone(definition),
            around,
            braces: self.reader.add_blocks(&blocks),
        };
        // The type that `Self` refers to, and the type parameters, are not looked up for a macro of
        // a module.
        let is_of_module = matches!(definition.id(), MacroId::Program(_));
        let owner = self.owner.clone().filter(|_| !is_of_module);
        let bounds = match is_of_module {
            true => HashMap::new(),
            false => self.bounds.clone(),
        };
        let owner = std::mem::replace(&mut self.reader.owner, owner);
        let bounds = std::mem::replace(&mut self.reader.bounds, bounds);
        let macros = self.local.len();
        self.open.push(definition.id().clone());
        self.tokens(definition.plain.clone(), &text);
        self.open.pop();
        self.local.truncate(macros);
        self.reader.owner = owner;
        self.reader.bounds = bounds;
        self.reader.scopes.in_text(outer);
    }

    fn tokens(&mut self, tokens: TokenStream, text: &TextOfRules) {
        let tokens: Vec<TokenTree> = tokens.into_iter().collect();
        let mut at = 0;
        while at < tokens.len() {
            at = match next_at(&tokens, at) {
                // Which macro a call in the rules of another macro refers to is not always known, so
                // the rules of one that is defined there are read here.
                Next::Definition(name, rules) => {
                    self.tokens(rules, text);
                    let read = Definition::without_rules(Word::of(name));
                    self.local.push(Rc::new(read));
                    at + DEFINITION_LEN
                }
                Next::Group(group) => {
                    let macros = self.local.len();
                    self.group(group, text);
                    if ends_definitions(&tokens, at) {
                        self.local.truncate(macros);
                    }
                    at + 1
                }
                Next::Skipped(end) => end,
                Next::Name(name) => {
                    self.name(&tokens, at, &name, text);
                    name.end
                }
            };
        }
    }

    fn group(&mut self, group: &Group, text: &TextOfRules) {
        let brace = brace_of(&text.braces, group);
        let outer = self.reader.enter(brace);
        if let Some(Brace::Scope(items)) = brace {
            let at = group.span_open().byte_range().start;
            let scope = (text.definition.id().clone(), at);
            self.in_rules.push((!items.is_empty()).then_some(scope));
            self.tokens(group.stream(), text);
            self.in_rules.pop();
        } else {
            self.tokens(group.stream(), text);
        }
        self.reader.leave(brace, outer);
    }

    /// The location of the name that starts at this position of the rules.
    fn location_of(&self, at: usize, text: &TextOfRules) -> Location {
        let reader = &*self.reader;
        let written = text.definition.written(at, 0);
        match written.map(|written| written.source()) {
            Some(Source::Rules { number, at }) => {
                let name = &self.name;
                reader.text.location_in_rules(self.bang, name, number, at)
            }
            // The macro has the positions of the text that defines it.
            Some(Source::Body(at)) => {
                let there = reader.text_around(&text.definition).location(at);
                Location {
                    place: there.place,
                    ..self.location.clone()
                }
            }
            None => self.location.clone(),
        }
    }

    fn name(&mut self, tokens: &[TokenTree], at: usize, name: &NameInTokens, text: &TextOfRules) {
        // A position in the rules is none of the text.
        let NameInTokens {
            path, end, kind, ..
        } = name;
        let place = start_of(&tokens[at]);
        match kind {
            NameKind::Other => {}
            NameKind::Method => {
                let ty = text.around.receivers.get(&place).cloned();
                if let Some(last) = path.last() {
                    let location = self.location_of(place, text);
                    self.reader.report_method(last, ty, None, location);
                }
            }
            NameKind::Path {
                is_called,
                may_call,
            } => {
                let known = text.around.names.get(&place).map(|name| name.certainty());
                let is_variable = path.len() == 1
                    && known.is_some_and(|certainty| certainty.is_variable(*is_called));
                if !is_variable {
                    let location = self.location_of(place, text);
                    self.reader
                        .report_path(path, Role::Unknown, *may_call, None, location);
                }
            }
            NameKind::Macro => {
                let before = at.checked_sub(1).map(|before| &tokens[before]);
                let is_crate = path.first().is_some_and(|first| first == "crate");
                if is_punct(before, '$') && !is_crate {
                    // `$name!(..)` may call any macro of the body.
                    for one in self.local.clone() {
                        self.rules(&one);
                    }
                }
                let definition = self.reader.definition_of(&BodyCall {
                    path,
                    args: &args_after(tokens, *end),
                    module: self.reader.module(),
                    local: &self.local,
                });
                match definition {
                    Some(definition) => self.rules(&definition),
                    None => {
                        let location = self.location_of(place, text);
                        self.reader.report_macro(path, None, location);
                    }
                }
            }
        }
    }
}
