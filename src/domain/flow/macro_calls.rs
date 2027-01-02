//! In [`flow`](super): a macro call: its arguments as written, its code walked or only what it
//! names counted.

use super::variables::root_name;
use super::{
    Count, Declared, Holds, InText, Inside, Line, Needs, NeedsInCode, Place, State, StayingCall,
    Walk, Wanted,
};
use crate::domain::ast::{Diagnostic, Effect};
use crate::domain::call_code::{CallCode, CodeOf, code_of_call};
use crate::domain::code::RsfxCode;
use crate::domain::edits::WalkedText;
use crate::domain::expanded_body::{Root as CodeRoot, Staying, ident_tokens};
use crate::domain::generated_items::bang_of;
use crate::domain::leaving::{
    MacroExit, args_may_leave, code_may_leave, macro_exit, rules_may_leave,
};
use crate::domain::macro_args::{MacroArgs, macro_args, matches_args, std_macro};
use crate::domain::members::{Environment, Members};
use crate::domain::names;
use crate::domain::names::{CallHere, Here};
use crate::domain::scopes::Scopes;
use crate::domain::spent::Use;
use crate::domain::symbols::{Open, Ty, names_of};
use crate::domain::types::{Around, Passed, macros_of_text};
use crate::domain::word::Word;
use std::cell::OnceCell;
use std::collections::BTreeSet;
use std::rc::Rc;
use syn::Expr;
use syn::ext::IdentExt;
use syn::spanned::Spanned;

/// The maximum number of nodes of the syntax trees around one of them, over all the texts that are
/// walked inside one another. A body that is deeper itself has its own depth.
///
/// The walk is recursive, and a call of a function (`id(id(..))`) needs the most stack for each
/// node. The test `code_of_macros_that_is_nested_to_the_maximum_does_not_overflow_the_stack` checks that
/// this value fits the default stack of a thread, which is smaller than the one that `rsfx` uses.
pub(super) const MAX_WALKED_NESTING: usize = 170;

/// The maximum number of tokens in the texts that are walked for one call in a body. The code of a
/// macro that uses its argument twice doubles at each level, and a text is walked again in each
/// iteration of a loop.
///
/// Without it, the walk of such a macro would not come to an end in any useful time. The test
/// `calls_that_double_their_code_are_walked_in_time` has one that reaches this number.
pub(super) const MAX_WALKED: usize = 400_000;

/// Which arguments a macro that only borrows its arguments reads.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum ReadOnly {
    /// Values, and the names captured by the format string at this argument index.
    Format(usize),
    /// A value that is matched against a pattern.
    Pattern,
}

impl<'a> Walk<'a> {
    /// The names that `format`, among the arguments `args` of a macro, captures from the enclosing
    /// (`"{t:?}"`) use their variables as a whole. A name that another argument gives (`t = n`) is
    /// not one of them.
    fn record_format_uses(&mut self, format: &Expr, args: &[Expr]) {
        let Some(text) = text_of(format) else {
            return;
        };
        let given: Vec<Word> = args
            .iter()
            .filter_map(|arg| match arg {
                Expr::Assign(named) => root_name(&named.left).map(Word::of),
                _ => None,
            })
            .collect();
        for shown in names_in_format(&text) {
            if given.contains(&shown) {
                continue;
            }
            if let Some(var) = self.var_of(&self.name_in(format.span(), shown)) {
                let at = format.span();
                self.record_use_of_var(var, &[], &Use::Whole, at, at.byte_range().start);
            }
        }
    }

    pub(super) fn macro_call(&mut self, mac: &syn::Macro) -> Option<Ty> {
        let code = Rc::clone(self.text.code());
        if code.takes_no_code(mac) {
            return None;
        }
        let path = names_of(&mac.path);
        let name = path.last().cloned().unwrap_or_default();
        let line = self.line(mac.path.span());
        if let Some(text) = self.text_of_call(mac) {
            return self.code_of_call(mac, text, Wanted::Nothing).0;
        }
        match code.staying(mac) {
            Some(Staying::Large { expansion, number }) if !self.counts_args(mac) => {
                let may_leave = code_may_leave(expansion, number);
                self.unwalked_call(mac, &name, may_leave, line);
                return None;
            }
            Some(staying) => return self.staying_call(mac, &name, staying, line),
            None => {}
        }
        if name == "include" {
            self.report(
                RsfxCode::E0107,
                format!(
                    "function `{}` includes Rust with `include!`, which rsfx cannot analyze; make it a `mod`",
                    self.func.name.written()
                ),
                line,
            );
        } else if self.text.scopes.is_console(&path) {
            self.require(&Effect::Console, false, "macro", name.written(), line);
            self.use_effect(
                &Effect::Console,
                Count {
                    min: 1,
                    max: Some(1),
                },
            );
        }
        let value = self.macro_args(mac, &name, line);
        self.exit_of_macro(mac);
        value
    }

    /// Whether the arguments of a call whose code is known count as they are written: its code is too
    /// long to be read.
    fn counts_args(&mut self, mac: &syn::Macro) -> bool {
        self.code_behind(mac).0.code.counts_args()
    }

    /// A call of a macro that cannot be expanded, or one of which it is not certain which macro it is
    /// one of: its arguments count as they are written.
    fn staying_call(
        &mut self,
        mac: &syn::Macro,
        name: &Word,
        staying: Staying<'_>,
        line: Line,
    ) -> Option<Ty> {
        let call = self.read_call(mac);
        let symbols = self.symbols;
        let mut needs = NeedsInCode::default();
        self.read_names(|here| {
            here.read_call(mac, &call.code, &mut |name, context, location| {
                needs.add(name, context, &location, false, symbols);
            });
            if !call.code.texts().is_empty() {
                here.read_args(mac, &mut |name, context, location| {
                    needs.add(name, context, &location, true, symbols);
                });
            }
        });
        self.require_needs(name, &needs.rest(), None, line);
        self.text.args_of.push(bang_of(mac));
        let value = self.macro_args(mac, name, line);
        self.text.args_of.pop();
        // It may be a macro of another crate.
        if let Staying::Uncertain = staying {
            self.exit_of_macro(mac);
        }
        let macros = (self.symbols).macros_of_call(self.text.code(), mac, self.module);
        if rules_may_leave(&macros)
            || (macro_args(name.key(), mac).is_none() && args_may_leave(mac))
        {
            self.doubt();
        }
        value
    }

    /// The path from here may have left the function or a loop instead.
    fn doubt(&mut self) {
        self.state.doubts.insert(self.next_doubt);
        self.next_doubt += 1;
    }

    /// The code of a call that stays in the body, or of one that stays in another text and whose
    /// arguments count as they are written. It is read once.
    fn read_call(&mut self, mac: &syn::Macro) -> Rc<StayingCall> {
        let bang = bang_of(mac);
        let key = (self.text.number, bang);
        if let Some(known) = self.calls.get(&key) {
            return Rc::clone(known);
        }
        let (symbols, module) = (self.symbols, self.module);
        let declared = Rc::clone(self.declared());
        let open = Rc::clone(&self.open);
        let environment = self.environment(&declared, &open);
        let here = CallHere {
            bang,
            how: names::Use::Value,
            around: Around {
                variables: Passed::new(),
                scopes: self.text.scopes.around(),
                owner: self.owner_type.clone(),
                bounds: self.bounds.clone(),
                params: Vec::new(),
            },
        };
        let (text, types) = (&self.text.place, &self.text.types);
        let of_body = &self.body_types;
        let code = code_of_call(text, types, of_body, here, &self.defined, environment);
        let CodeOf::Call(code) = code else {
            unreachable!("a call that stays is one of a known macro, and takes code");
        };
        let mut members = Members::clone(&declared.members);
        let braces = code.texts().iter().map(|own| {
            let code = own.code.code();
            let mut scopes = Scopes::within(symbols, module, code.text(), &own.around.scopes);
            Rc::new(members.add_code(&code.root(), &mut scopes))
        });
        let braces: Vec<_> = braces.collect();
        let members = Rc::new(members);
        let declared = braces.into_iter().map(|braces| {
            Rc::new(Declared {
                members: Rc::clone(&members),
                braces,
            })
        });
        for own in code.texts() {
            let defined = macros_of_text(own.code.code(), &own.types);
            self.defined.extend(defined);
        }
        let call = Rc::new(StayingCall {
            declared: declared.collect(),
            code,
        });
        self.calls.insert(key, Rc::clone(&call));
        call
    }

    /// The text with the code of this call in the current one (`None`: the call is not walked in such
    /// a text, or the walk would be too deep or too long).
    pub(super) fn text_of_call(&mut self, mac: &syn::Macro) -> Option<InText<'a>> {
        let code = Rc::clone(self.text.code());
        let Some(Staying::Large { .. }) = code.staying(mac).filter(|_| !code.takes_no_code(mac))
        else {
            return None;
        };
        let bang = bang_of(mac);
        let (call, number) = self.code_behind(mac);
        let CallCode::Texts(texts) = &call.code else {
            return None;
        };
        let own = &texts[number];
        let in_text = own.code.code();
        let depth = self.text.depth + code.depth_of(bang);
        let max = MAX_WALKED_NESTING.max(self.texts[0].place.code().nesting());
        if let CodeRoot::Tokens(_) = in_text.root() {
            return None;
        }
        if depth + in_text.nesting() > max || self.walked + in_text.len() > MAX_WALKED {
            return None;
        }
        let key = (self.text.number, bang);
        let known = self.texts_of_calls.get(&key).copied();
        let known = known.unwrap_or_else(|| {
            self.texts.push(WalkedText::new(&own.code));
            self.texts.len() - 1
        });
        self.texts_of_calls.insert(key, known);
        // The code stands where the call is.
        let mut scopes = self.text.scopes.clone();
        scopes.in_text(in_text.text());
        let text = InText::new(known, Rc::clone(&own.code), Rc::clone(&own.types), scopes);
        Some(InText {
            declared: OnceCell::from(Rc::clone(&call.declared[number])),
            own: Some((Rc::clone(&call), number)),
            depth,
            ..text
        })
    }

    /// Walks the code of a call in its text, as if it stood in the place of the call.
    pub(super) fn code_of_call(
        &mut self,
        mac: &syn::Macro,
        text: InText<'a>,
        wanted: Wanted,
    ) -> (Option<Ty>, Place) {
        self.texts[self.text.number].leave_out(mac);
        self.walked += text.code().len();
        let outer = std::mem::replace(&mut self.text, text);
        let code = Rc::clone(self.text.code());
        self.check_usings(&code);
        self.add_usings(code.usings());
        let result = self.root_of_call(code.root(), wanted);
        self.text = outer;
        if self.text.own.is_none() {
            self.walked = 0;
        }
        result
    }

    fn root_of_call(&mut self, root: CodeRoot<'_>, wanted: Wanted) -> (Option<Ty>, Place) {
        let tail = matches!(wanted, Wanted::Value { tail: true });
        let value = match (root, wanted) {
            (CodeRoot::Value(value), Wanted::Place) => return self.place_unchecked(value),
            (CodeRoot::Value(value), _) => self.value(value, tail),
            (CodeRoot::Block(block), _) => self.block(block, tail),
            (root, _) => {
                self.statements_of_call(root);
                if tail {
                    self.exit(false);
                }
                None
            }
        };
        (value, Place::Temp)
    }

    /// The code of a call in the place of a statement, an item or a member: what it declares is in
    /// scope behind the call.
    fn statements_of_call(&mut self, root: CodeRoot<'_>) {
        let mut inside = Inside {
            owner: self.owner_of_item.clone(),
            ..Inside::default()
        };
        match root {
            CodeRoot::Statements(stmts) => {
                for stmt in stmts {
                    self.enter_statement(stmt, None);
                    self.statement(stmt);
                }
                return;
            }
            CodeRoot::Impl(items) => inside.add_impl(items),
            CodeRoot::Trait(items) => inside.add_trait(items),
            _ => return,
        }
        self.code_in_item(&inside);
    }

    /// The call with the code of this one, and the number of the text with it.
    fn code_behind(&mut self, mac: &syn::Macro) -> (Rc<StayingCall>, usize) {
        if let Some((call, number)) = &self.text.own
            && let Some(text) = call.code.texts()[*number].calls.get(&bang_of(mac))
        {
            return (Rc::clone(call), *text);
        }
        (self.read_call(mac), 0)
    }

    /// A call whose code is known, but not walked. What it does is not known beyond what its names
    /// need, and nothing is reported that depends on it.
    fn unwalked_call(&mut self, mac: &syn::Macro, name: &Word, may_leave: bool, line: Line) {
        let symbols = self.symbols;
        let (call, number) = self.code_behind(mac);
        let mut needs = NeedsInCode::default();
        let is_written = macro_args(name.key(), mac).is_some();
        self.read_names(|here| {
            let texts = call.code.texts_behind(number);
            here.read_texts(texts, &mut |name, context, location| {
                needs.add(name, context, &location, false, symbols);
            });
            if is_written {
                here.read_args(mac, &mut |name, context, location| {
                    needs.add(name, context, &location, true, symbols);
                });
            }
        });
        if needs.has_arguments() {
            let code = Rc::clone(self.text.code());
            self.add_usings(code.usings_in(bang_of(mac)));
            self.require_needs(name, &needs.rest(), None, line);
            self.needs_of_args(mac, name, line);
        } else {
            self.texts[self.text.number].leave_out(mac);
            self.require_needs(name, &needs.all(), None, line);
        }
        self.use_linear_args(mac);
        if may_leave {
            self.doubt();
        }
    }

    /// Walks the arguments of a call as they are written, only for the effects that they use, with their
    /// states, and the capabilities that they pass: their place in the control flow is not known.
    fn needs_of_args(&mut self, mac: &syn::Macro, name: &Word, line: Line) {
        let before = self.state.clone();
        let (known, exits) = (self.diagnostics.len(), self.exits.len());
        let loops = std::mem::take(&mut self.loops);
        let destructured = std::mem::take(&mut self.destructured_on_exit);
        let reported_vars = self.reported_vars.clone();
        let reported_state_errors = self.reported_state_errors.clone();
        let reused_patterns = self.reused_patterns.clone();
        let moves = self.moves.clone();
        self.text.args_of.push(bang_of(mac));
        self.macro_args(mac, name, line);
        self.text.args_of.pop();
        self.moves = moves;
        self.reused_patterns = reused_patterns;
        self.reported_state_errors = reported_state_errors;
        self.reported_vars = reported_vars;
        self.destructured_on_exit = destructured;
        self.loops = loops;
        self.exits.truncate(exits);
        let found = self.diagnostics.split_off(known);
        let found = found.into_iter().filter(|(one, _)| !is_of_state(one));
        self.diagnostics.extend(found);
        let State { usage, index, .. } = std::mem::replace(&mut self.state, before);
        (self.state.usage, self.state.index) = (usage, index);
    }

    /// The linear values that the code of a call names count as used: what becomes of them is not
    /// known.
    fn use_linear_args(&mut self, mac: &syn::Macro) {
        let code = Rc::clone(self.text.code());
        let positions = code.args_of(bang_of(mac));
        let named = code.args_named_by(bang_of(mac)).into_iter();
        let named = named.filter_map(|number| positions.get(number).copied());
        let named: BTreeSet<usize> = named.collect();
        let mut names = Vec::new();
        ident_tokens(mac.tokens.clone(), &mut names);
        names.retain(|name| named.contains(&name.span().byte_range().start));
        for name in names {
            if let Some(var) = self.var_at(&name) {
                self.take(Place::Var(var));
            }
        }
    }

    fn environment<'e>(&self, declared: &'e Declared, open: &'e Open) -> Environment<'e>
    where
        'a: 'e,
    {
        Environment {
            symbols: self.symbols,
            module: self.module,
            returns: self.symbols.into(),
            members: &declared.members,
            open,
        }
    }

    /// Calls `read` with the current place, from which the names in the code of a macro are read.
    fn read_names(&self, read: impl FnOnce(&Here<'_, '_>)) {
        let declared = self.declared();
        read(&Here {
            environment: self.environment(declared, &self.open),
            text: &self.text.place,
            types: &self.text.types,
            body: (&self.texts[0].place, &self.body_types),
            scopes: &self.text.scopes,
            owner: self.owner_type.as_ref(),
            bounds: &self.bounds,
            members: &declared.members,
            braces: &declared.braces,
            defined: &self.defined,
        });
    }

    /// Walks the arguments of a macro call as they are written.
    fn macro_args(&mut self, mac: &syn::Macro, name: &Word, line: Line) -> Option<Ty> {
        let Some(args) = macro_args(name.key(), mac) else {
            self.opaque_macro(name, mac, line);
            return None;
        };
        let read_only = read_only_macro(name.key());
        let only_reads = read_only.is_some();
        let mut value = None;
        if only_reads {
            for format in &args {
                for shown in text_of(format)
                    .iter()
                    .flat_map(|text| names_in_format(text))
                {
                    let name = self.name_in(format.span(), shown);
                    if self.root_of(&name).is_some() {
                        continue;
                    }
                    if self
                        .text
                        .scopes
                        .value(std::slice::from_ref(&name.text))
                        .is_state()
                    {
                        self.use_static(name.text.written(), line);
                    }
                }
            }
        }
        let mut matched = None;
        match read_only {
            Some(ReadOnly::Format(at)) => {
                if let Some(format) = args.get(at) {
                    self.record_format_uses(format, &args);
                }
            }
            // The value is matched against its pattern, like the scrutinee of a `match`.
            Some(ReadOnly::Pattern) => matched = matches_args(mac),
            None => {}
        }
        for (at, arg) in args.iter().enumerate() {
            let arg = match arg {
                Expr::Assign(named) if only_reads => &named.right,
                _ => arg,
            };
            if only_reads {
                let ty = match &matched {
                    Some(matched) if at == 0 => {
                        self.record_use(arg, &Use::By(&matched.pat));
                        let (ty, place) = self.scrutinee(arg);
                        self.discard_temporary(ty.as_ref(), place, self.line(arg.span()));
                        ty
                    }
                    _ => self.borrow_value(arg),
                };
                if at == 0 && matches!(name.key(), "write" | "writeln") {
                    self.use_io_method(
                        arg,
                        ty.as_ref(),
                        "write_fmt",
                        &format!("{}!", name.written()),
                        line,
                    );
                }
            } else {
                value = self.value(arg, false);
            }
        }
        if matches!(name.key(), "assert" | "ensure")
            && let Some((idx, true)) = args.first().and_then(|arg| self.emptiness_test(arg))
        {
            self.take(Place::Var(idx));
        }
        value.filter(|_| name == "dbg")
    }

    /// The exit from the function that a macro of the standard library or of another crate has after
    /// its arguments.
    fn exit_of_macro(&mut self, mac: &syn::Macro) {
        // A panic is not an exit that is checked. An error is, so the linear values and the grades
        // are checked there.
        match macro_exit(mac) {
            MacroExit::Panics => self.state.reachable = false,
            MacroExit::ReturnsError => {
                self.early_exit(true);
                self.exit(true);
                self.state.reachable = false;
            }
            MacroExit::MayReturnError => {
                self.early_exit(true);
                self.exit(true);
            }
            MacroExit::Continues => {}
        }
    }

    /// A macro whose arguments are not Rust expressions: they must contain nothing that the checks
    /// track.
    fn opaque_macro(&mut self, name: &Word, mac: &syn::Macro, line: Line) {
        let symbols = self.symbols;
        let mut needs = NeedsInCode::default();
        self.read_names(|here| {
            here.read_args(mac, &mut |name, context, location| {
                needs.add(name, context, &location, false, symbols);
            });
        });
        let mut names = Vec::new();
        ident_tokens(mac.tokens.clone(), &mut names);
        for name in &names {
            if let Some(var) = self.var_at(name) {
                self.refill_at(var, &[]);
            }
        }
        let linear = names.iter().find(|name| {
            let var = self.var_at(name);
            var.is_some_and(|var| self.state.vars[var].holds != Holds::Nothing)
        });
        let linear = linear.map(|name| Word::of(name).written().to_string());
        self.require_needs(name, &needs.rest(), linear, line);
    }

    /// Requires what the code of a macro needs at this point. `linear` is a linear value in arguments
    /// that cannot be parsed.
    fn require_needs(&mut self, name: &Word, needs: &Needs, linear: Option<String>, line: Line) {
        for effect in &needs.effects {
            self.require(effect, false, "macro", name.written(), line);
            self.use_effect(effect, Count { min: 0, max: None });
        }
        if let Some(followed) = needs.capability.clone().or(linear) {
            self.report(
                RsfxCode::E0107,
                format!(
                    "function `{}` uses `{followed}` inside `{}!`, which rsfx cannot analyze; bind the value with `let` first",
                    self.func.name.written(),
                    name.written()
                ),
                line,
            );
        }
    }
}

/// Whether a rule is about what happened before on the way through the function.
fn is_of_state(one: &Diagnostic) -> bool {
    use RsfxCode::{E0201, E0203, E0206, E0301, E0302};
    let codes = [E0201, E0203, E0206, E0301, E0302];
    codes.iter().any(|code| one.code == *code)
}

/// The macros of the standard library and of `anyhow` that only borrow their arguments
/// (`None`: it is none of them, and moves what it is given).
pub(super) fn read_only_macro(name: &str) -> Option<ReadOnly> {
    match name {
        "bail" | "anyhow" => return Some(ReadOnly::Format(0)),
        "ensure" => return Some(ReadOnly::Format(1)),
        _ => {}
    }
    let known = std_macro(name)?;
    match known.args {
        // Without a format string, the macro moves its arguments: `vec!`, `dbg!`.
        MacroArgs::Values => known.format.map(ReadOnly::Format),
        MacroArgs::Pattern => Some(ReadOnly::Pattern),
    }
}

fn text_of(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Lit(syn::ExprLit {
            lit: syn::Lit::Str(text),
            ..
        }) => Some(text.value()),
        _ => None,
    }
}

/// The names that a format string captures from the enclosing scope: `"{COUNT:?}"`.
pub fn names_in_format(text: &str) -> Vec<Word> {
    let text = text.replace("{{", "");
    let parts = text.split('{').skip(1);
    let names = parts.filter_map(|part| part.split(['}', ':']).next());
    // A keyword is captured as `{type}`, and is the variable `r#type`. `{r#a}` is an error.
    let is_captured = |name: &str| {
        let ident = syn::parse::Parser::parse_str(syn::Ident::parse_any, name);
        name != "_" && ident.is_ok_and(|ident| ident == name)
    };
    names
        .filter(|name| !name.starts_with("r#") && is_captured(name))
        .map(Word::captured)
        .collect()
}
