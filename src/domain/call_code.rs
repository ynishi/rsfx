//! The code of a macro call that stays in the text of a body: what a rule reads for it, and whether
//! its arguments count where they are written. This is decided only here, by [`code_of_call`].
//!
//! ```text
//! a call that stays --> code_of_call --> CodeOf
//!   no macro of the body or of the program         --> NotDefined
//!   its arguments are not code (`stringify!`)      --> NotCode
//!   its code is known, but is not in the text      --> texts of its own
//!     it is not certain which macro it is one of   --> and the arguments as they are written
//!     it has too much code                         --> and the rules, and the arguments
//!   it cannot be expanded                          --> the rules of its macro, and the arguments
//! ```
//!
//! ## The texts of a call
//!
//! The first text has the code of the call ([`ExpandedBody::of_call`]), with that of the calls in it
//! as far as it fits. Each call that stays there has the next text, and so on:
//!
//! ```text
//! call --> text --> infer_call --> what is around the calls and the pieces in it
//!   ^                                |
//!   +--- a call that stays in it <---+--> the same as a piece that was read: not read again
//! ```
//!
//! The calls wait in a queue, so the depth of a macro that calls itself is not that of the stack. A
//! call in the code of its own piece is not read: `rustc` rejects a macro that calls itself without
//! end.
//!
//! ## The same code again
//!
//! A macro may lead to equal calls. Their code is the same piece, but it may mean something else at
//! the second place, and is read again unless all of this is equal ([`Known`]):
//!
//! - the syntax that the call stands for, and whether its value is only compared,
//! - the call in the body that leads to it, which has the line of a diagnostic,
//! - the scopes around it that declare anything,
//! - the variables that its arguments name, with their types, and
//! - the type that `Self` refers to.
//!
//! ## Types
//!
//! The value of a call may decide the type of a variable around it, which the code of another call
//! gets. So a text is inferred again as long as there are new types for it, at most [`MAX_TYPED`]
//! times.
//!
//! ## Macros that a text defines
//!
//! A macro that the code of a call defines is in scope after the call, too. Its rules name the
//! variables where it is defined, which is in the text of that call. So what is known there
//! ([`AroundMacros`]) is kept for the texts that follow, also for those of later calls in the body.
//! The texts are in the order of the code, and a macro is looked up first in those around a call,
//! and then from the last one before it to the first.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use crate::domain::expanded_body::{CodeOfFn, ExpandedBody, Place};
use crate::domain::macro_code::{Environment, is_same_type};
use crate::domain::macros::{CodeOfCall, Definition, MacroId, is_certainly_of, positions_of_args};
use crate::domain::names::{CallHere, Use, UsesInText, uses_of_calls};
use crate::domain::scopes::{Scopes, ScopesAround};
use crate::domain::symbols::Ty;
use crate::domain::types::{
    Around, AroundMacro, AroundMacros, BodyTypes, Passed, Variable, infer_call, macros_of_text,
};

/// The maximum number of pieces that are read for one call in a body. Beyond it, all the rules of
/// its macro are read as well.
pub(crate) const MAX_READ: usize = 4_000;

/// The maximum number of times that the types in one text are inferred again.
const MAX_TYPED: usize = 256;

/// A text with code of a call.
pub(crate) struct OwnText {
    pub(crate) code: Rc<CodeOfFn>,
    pub(crate) types: Rc<BodyTypes>,
    pub(crate) around: Around,
    /// How the value of the code is used.
    pub(crate) how: Use,
}

/// The macro of a call all of whose rules are read, with the macros in scope at the call that are
/// none of the program.
pub(crate) struct RulesOfCall {
    pub(crate) definition: Rc<Definition>,
    pub(crate) local: Vec<Rc<Definition>>,
}

/// What a rule reads for a call of a macro of the body or of the program.
pub(crate) enum CallCode {
    /// Only these texts: an argument counts where they have it.
    Texts(Vec<OwnText>),
    /// The texts, and all the arguments as they are written.
    TextsAndArgs(Vec<OwnText>),
    /// The rules, and all the arguments as they are written.
    RulesAndArgs(RulesOfCall),
    /// All of these.
    All(Vec<OwnText>, RulesOfCall),
}

/// What a macro call is.
pub(crate) enum CodeOf {
    /// Neither the body nor the program defines its macro.
    NotDefined,
    /// Its arguments are not code.
    NotCode,
    Call(CallCode),
}

/// The code of a call that stays in `text`, a body or a contract with these types. `defined` are the
/// macros that the texts of the calls before it define.
pub(crate) fn code_of_call(
    text: &Rc<CodeOfFn>,
    types: &Rc<BodyTypes>,
    call: CallHere,
    defined: &AroundMacros,
    environment: Environment<'_>,
) -> CodeOf {
    let calls = text.code().calls();
    if calls.takes_no_code(call.bang) {
        return CodeOf::NotCode;
    }
    let Some(own) = calls.at(call.bang) else {
        return CodeOf::NotDefined;
    };
    let rules = || RulesOfCall {
        definition: Rc::clone(&own.definition),
        local: own.local.clone(),
    };
    let CodeOfCall::Expanded { .. } = &own.code else {
        return CodeOf::Call(CallCode::RulesAndArgs(rules()));
    };
    let mut reading = TextsOfCall {
        environment,
        text,
        types,
        defined,
        texts: Vec::new(),
        known: BTreeMap::new(),
        pieces: 0,
        is_cut: false,
    };
    reading.read(call);
    reading.infer_again();
    let TextsOfCall { texts, is_cut, .. } = reading;
    let texts: Vec<OwnText> = texts.into_iter().map(|one| one.own).collect();
    let is_certain = is_certainly_of(own.is_known, own.is_certain);
    CodeOf::Call(match (texts.is_empty(), is_cut, is_certain) {
        // That is not expected: the code is known.
        (true, _, _) => CallCode::RulesAndArgs(rules()),
        (false, true, _) => CallCode::All(texts, rules()),
        (false, false, true) => CallCode::Texts(texts),
        (false, false, false) => CallCode::TextsAndArgs(texts),
    })
}

/// A text while the others are made.
struct Reading {
    own: OwnText,
    /// The type of its value.
    value: Option<Ty>,
    /// The types of the calls that stay in it, as they were inferred last.
    values: BTreeMap<usize, Ty>,
    /// The call that it is the code of: the number of its text (`None`: the body), and its `!`.
    call: (Option<usize>, usize),
    /// The variables that its tokens name which are from the rules of a macro that is defined outside
    /// of it, by their position.
    in_rules: Passed,
    /// The macros that it defines.
    macros: AroundMacros,
    /// The number of times that its types were inferred again.
    inferred: usize,
    /// The pieces around the call.
    open: BTreeSet<usize>,
    /// What has the code of each call that stays in it, by the position of the `!`.
    calls: BTreeMap<usize, ReadAt>,
}

/// Where a piece was read.
#[derive(Clone, Copy)]
enum ReadAt {
    /// It is the one of this text.
    Text(usize),
    /// It is in this text, in the place of a call.
    Piece { text: usize, number: usize },
}

/// A piece that was read, with what its code may mean something else for.
struct Known {
    place: Place,
    how: Use,
    /// The innermost call in the body that leads to it.
    call: usize,
    /// The marks are the addresses of the scopes, which are kept for them.
    marks: Vec<usize>,
    _scopes: ScopesAround,
    /// By the number of the argument.
    variables: Passed,
    owner: Option<Ty>,
}

impl Known {
    /// `variables` are those that the arguments name, by the number of the argument.
    fn new(place: Place, how: Use, call: usize, variables: Passed, around: &Around) -> Self {
        Self {
            place,
            how,
            call,
            marks: around.scopes.marks(),
            _scopes: around.scopes.clone(),
            variables,
            owner: around.owner.clone(),
        }
    }

    /// Whether the piece means the same in both.
    fn is_same(&self, other: &Self) -> bool {
        self.place == other.place
            && self.how == other.how
            && self.call == other.call
            && self.marks == other.marks
            && is_same_known(self.owner.as_ref(), other.owner.as_ref())
            && are_same_variables(&self.variables, &other.variables)
    }
}

fn are_same_variables(one: &Passed, other: &Passed) -> bool {
    let is_same = |(one, other): (&Variable, &Variable)| {
        one.binding == other.binding
            && one.certainty == other.certainty
            && is_same_known(one.ty.as_ref(), other.ty.as_ref())
    };
    one.len() == other.len()
        && one.keys().eq(other.keys())
        && one.values().zip(other.values()).all(is_same)
}

/// Whether the two types are equal, or none of them is known.
fn is_same_known(one: Option<&Ty>, other: Option<&Ty>) -> bool {
    match (one, other) {
        (None, None) => true,
        (Some(one), Some(other)) => is_same_type(one, other),
        _ => false,
    }
}

fn are_same_types(one: &BTreeMap<usize, Ty>, other: &BTreeMap<usize, Ty>) -> bool {
    one.len() == other.len()
        && one.keys().eq(other.keys())
        && one
            .values()
            .zip(other.values())
            .all(|(one, other)| is_same_type(one, other))
}

/// The texts of one call in a body.
struct TextsOfCall<'c, 'a> {
    environment: Environment<'a>,
    /// The body with the call.
    text: &'c Rc<CodeOfFn>,
    types: &'c Rc<BodyTypes>,
    /// The macros that the texts of the calls before define.
    defined: &'c AroundMacros,
    /// In the order of the code. The text with a call is before that of the call.
    texts: Vec<Reading>,
    /// The pieces that were read, by their number in the expansion.
    known: BTreeMap<usize, Vec<(Known, ReadAt)>>,
    /// The number of pieces in the texts.
    pieces: usize,
    /// Whether a piece was not read because of the limit.
    is_cut: bool,
}

impl TextsOfCall<'_, '_> {
    fn read(&mut self, call: CallHere) {
        // The next one is the last. So the calls in a text come before those that follow it.
        let mut waiting = vec![(None, call)];
        while let Some((within, call)) = waiting.pop() {
            let bang = call.bang;
            let read = self.read_call(within, call, &mut waiting);
            if let (Some(within), Some(read)) = (within, read) {
                self.texts[within].calls.insert(bang, read);
            }
        }
    }

    /// The text of this number (`None`: the body), with its types.
    fn text(&self, number: Option<usize>) -> (&Rc<CodeOfFn>, &Rc<BodyTypes>) {
        match number {
            None => (self.text, self.types),
            Some(number) => {
                let own = &self.texts[number].own;
                (&own.code, &own.types)
            }
        }
    }

    /// Makes the text of a call in the text `within`, unless its code was read. Returns what has the
    /// code (`None`: it is not read). The calls that stay in the text are added to `waiting`.
    fn read_call(
        &mut self,
        within: Option<usize>,
        call: CallHere,
        waiting: &mut Vec<(Option<usize>, CallHere)>,
    ) -> Option<ReadAt> {
        let (text, types) = self.text(within);
        let (text, types) = (Rc::clone(text), Rc::clone(types));
        let code = text.code();
        let bang = call.bang;
        let CodeOfCall::Expanded { number, .. } = &code.calls().at(bang)?.code else {
            return None;
        };
        let open = self.open_at(within, code, bang);
        if open.contains(number) {
            return None;
        }
        // A call in a pattern or in a type is not read with the types.
        let around = types.calls.get(&bang).cloned().unwrap_or(call.around);
        let args = positions_of_args(&call.args);
        let used = code_names(code, bang, &args, &around);
        let known = Known::new(
            code.place_of(bang),
            call.how,
            code.map.call_in_body(bang),
            used,
            &around,
        );
        let all = self.known.entry(*number).or_default();
        if let Some((_, read)) = all.iter().find(|(one, _)| one.is_same(&known)) {
            return Some(*read);
        }
        let Some(most) = MAX_READ.checked_sub(self.pieces).filter(|most| *most > 0) else {
            self.is_cut = true;
            return None;
        };
        let Environment {
            symbols, module, ..
        } = self.environment;
        let own = symbols.text_of_call(code, bang, &call.args, most, module)?;
        let at = self.texts.len();
        let read = ReadAt::Text(at);
        all.push((known, read));
        let values = BTreeMap::new();
        let own = Rc::new(text.of_call(own));
        let in_rules = self.variables_in_rules(own.code(), within, at);
        let (types, value) = self.infer(&own, &around, &in_rules, &values);
        let types = Rc::new(types);
        let macros = macros_of_text(own.code(), &types);
        let uses = uses_of_calls(&own, &types, &around, call.how, self.environment);
        self.add_pieces(at, *number, &own, &types, &uses);
        let calls = uses.calls.into_iter().rev();
        waiting.extend(calls.map(|call| (Some(at), call)));
        self.texts.push(Reading {
            own: OwnText {
                code: own,
                types,
                around,
                how: call.how,
            },
            value,
            values,
            call: (within, bang),
            in_rules,
            macros,
            inferred: 0,
            open,
            calls: BTreeMap::new(),
        });
        Some(read)
    }

    /// The numbers of the pieces around the call in the text `within` whose `!` is at `bang`.
    fn open_at(&self, within: Option<usize>, code: &ExpandedBody, bang: usize) -> BTreeSet<usize> {
        let mut open = match within {
            None => BTreeSet::new(),
            Some(within) => self.texts[within].open.clone(),
        };
        let around = code.map.placed_pieces();
        let around = around.filter(|piece| piece.range.contains(&bang));
        open.extend(around.map(|piece| piece.number));
        open
    }

    /// Adds the pieces in the text of the number `at` to those that were read. `own` is the piece of
    /// its call, which is added already.
    fn add_pieces(
        &mut self,
        at: usize,
        own: usize,
        code: &CodeOfFn,
        types: &BodyTypes,
        uses: &UsesInText,
    ) {
        for piece in code.code().map.placed_pieces() {
            self.pieces += 1;
            let number = piece.number;
            // Of a piece in the place of a pattern, a type or a member, it is not known what is
            // around it, so each of its calls is read.
            if number != own
                && let Some(around) = types.pieces.get(&number)
                && let Some(how) = uses.pieces.get(&number)
            {
                let variables = around.variables.clone();
                let known = Known::new(piece.place, *how, piece.call, variables, around);
                let read = ReadAt::Piece { text: at, number };
                self.known.entry(number).or_default().push((known, read));
            }
        }
    }

    /// What is known around a macro that a text of a call defines, for the text of the number `at`,
    /// whose call is in the text `within`.
    fn around_macro(&self, id: &MacroId, within: Option<usize>, at: usize) -> Option<&AroundMacro> {
        let around = std::iter::successors(within, |at| self.texts[*at].call.0);
        let mut texts = around.chain((0..at).rev());
        let of_text = texts.find_map(|at| self.texts[at].macros.get(id));
        of_text.or_else(|| self.defined.get(id))
    }

    /// The variables that the tokens of a text name which are from the rules of a macro that is
    /// defined outside of it ([`Reading::in_rules`]).
    fn variables_in_rules(&self, code: &ExpandedBody, within: Option<usize>, at: usize) -> Passed {
        let named = code.map.defined_outside();
        let named = named.filter_map(|(token, definition, there)| {
            let variable = match definition.id() {
                MacroId::Program(_) => None,
                MacroId::Body(_) => {
                    let around = self.types.given.get(&definition.name_at?)?;
                    around.get(&definition.defined_at(there)?)
                }
                id @ MacroId::Generated(_) => {
                    let around = self.around_macro(id, within, at)?;
                    around.variables.get(&there)
                }
            };
            Some((token, variable?.clone()))
        });
        named.collect()
    }

    fn infer(
        &self,
        code: &CodeOfFn,
        around: &Around,
        in_rules: &Passed,
        values: &BTreeMap<usize, Ty>,
    ) -> (BodyTypes, Option<Ty>) {
        let Environment {
            symbols,
            module,
            returns,
            ..
        } = self.environment;
        let code = code.code();
        let scopes = Scopes::within(symbols, module, code.text(), &around.scopes);
        infer_call(code, around, in_rules, scopes, returns, values)
    }

    /// Infers the types again with those of the calls that stay in each text, until there are no new
    /// ones.
    fn infer_again(&mut self) {
        let mut is_new = true;
        while is_new {
            is_new = false;
            for at in (0..self.texts.len()).rev() {
                let values = self.values_in(at);
                if !are_same_types(&values, &self.texts[at].values) {
                    self.texts[at].values = values;
                    is_new |= self.infer_text(at);
                }
            }
            for at in 0..self.texts.len() {
                let (within, bang) = self.texts[at].call;
                let held = &self.texts[at];
                let (_, types) = self.text(within);
                let around = types.calls.get(&bang);
                let around = around
                    .filter(|one| !are_same_variables(&one.variables, &held.own.around.variables));
                let in_rules = self.variables_in_rules(held.own.code.code(), within, at);
                let is_same = are_same_variables(&in_rules, &held.in_rules);
                if around.is_some() || !is_same {
                    let around = around.cloned();
                    let text = &mut self.texts[at];
                    text.in_rules = in_rules;
                    text.own.around = around.unwrap_or_else(|| text.own.around.clone());
                    is_new |= self.infer_text(at);
                }
            }
        }
    }

    /// The types of the calls that stay in the text of this number, as far as they are known.
    fn values_in(&self, at: usize) -> BTreeMap<usize, Ty> {
        let calls = self.texts[at].calls.iter();
        let values = calls.filter_map(|(bang, read)| {
            let value = match read {
                ReadAt::Text(text) => self.texts[*text].value.as_ref(),
                ReadAt::Piece { text, number } => self.texts[*text].own.types.values.get(number),
            };
            Some((*bang, value.filter(|ty| ty.is_known())?.clone()))
        });
        values.collect()
    }

    /// Infers the types of a text again. Returns false if that was done too often.
    fn infer_text(&mut self, at: usize) -> bool {
        let text = &self.texts[at];
        if text.inferred >= MAX_TYPED {
            return false;
        }
        let own = &text.own;
        let (types, value) = self.infer(&own.code, &own.around, &text.in_rules, &text.values);
        let text = &mut self.texts[at];
        text.macros = macros_of_text(text.own.code.code(), &types);
        text.own.types = Rc::new(types);
        text.value = value;
        text.inferred += 1;
        true
    }
}

/// The variables around a call that its code names, by the number of the argument. `args` are the
/// positions of the arguments in the text with the call.
fn code_names(code: &ExpandedBody, bang: usize, args: &[usize], around: &Around) -> Passed {
    let numbers = code.args_named_by(bang).into_iter();
    let named = numbers.filter_map(|number| {
        let variable = around.variables.get(args.get(number)?)?;
        Some((number, variable.clone()))
    });
    named.collect()
}
