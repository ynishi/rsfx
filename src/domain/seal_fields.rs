//! `#[seal_fields(Type::field, ..)]` on a `mod`: only that module, and its nested modules, may
//! access the field of a value ([`E0412`](crate::domain::code::RsfxCode::E0412)). Rust ties the
//! visibility of a field to the module of its struct; this attribute restricts a field to another
//! module, for example the text of an attribute to the module that interprets it.
//!
//! ```text
//! x.text                    accesses it: read, borrow, assign, method call
//! Attr { text, .. }         as a pattern, accesses it, unless `text: _` or `text` is absent
//! Attr { text: s }          as an expression, constructs a value, and is allowed everywhere
//! ```
//!
//! Checked are the bodies of functions and methods, contracts, and the values of `const` and
//! `static`.
//!
//! ## Macros
//!
//! The tokens in the rules of a macro belong to the module that defines it. They are checked where
//! the macro is called, with the types known there:
//!
//! ```text
//! body --> ExpandedBody --> Scan: each field, for the module that its token belongs to --> E0412,
//!               |                                                                          W0405
//!               +--> Judged: the tokens that a call has in its place, and the macros of the calls
//!                      |     that stay
//!                      v
//! rules of a macro --> the tokens that are left, without types --> W0405
//! ```
//!
//! A field of a tuple struct is selected by its position, so the module that uses it is that of the
//! parentheses around the parts, and not that of the part in its place.
//!
//! So the rules are read where they are written only as far as no call tells what they do:
//!
//! - a rule that no call in a body uses,
//! - all the rules of a macro that a call among the items of a module leads to: the functions that
//!   it generates are not checked here,
//! - all the rules of a macro that a call which cannot be expanded leads to,
//! - all the rules of a macro that a call outside every body, contract and value leads to, as in a
//!   type, a discriminant or a signature.
//!
//! ## Which struct a field belongs to
//!
//! A pattern names it by its path, which is resolved in the block that it is written in
//! ([`scopes`](crate::domain::scopes)). For `x.text`, the type of `x` is inferred as far as possible
//! without the compiler (`types`), and resolved to its declaration in a module or in the body, so a
//! field of the same name in another struct is distinguished, also when the two structs have the
//! same name.
//! [`E0412`](crate::domain::code::RsfxCode::E0412) is reported where the struct is known to be the
//! sealed one, and nothing where it is known to be another one. Where it is unknown,
//! [`W0405`](crate::domain::code::RsfxCode::W0405) is reported.
//!
//! ## Diagnostics
//!
//! - [`E0412`](crate::domain::code::RsfxCode::E0412): fix by calling a function of the module that
//!   the field is sealed to.
//! - [`E0413`](crate::domain::code::RsfxCode::E0413): fix by naming a field of a struct of the
//!   program (`Type::field`), with the attribute on a `mod`, and in only one module.
//! - [`W0405`](crate::domain::code::RsfxCode::W0405): fix by writing a type annotation
//!   (`let x: Type = ..`).
//!
//! ## Limitations
//!
//! The expansions of `#[derive(..)]` are not checked: they copy, compare or format the field, and
//! do not interpret it.

use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use proc_macro2::{Delimiter, Span as ProcSpan, TokenStream, TokenTree};
use quote::ToTokens;
use syn::spanned::Spanned;
use syn::visit::Visit;
use syn::{Expr, Pat};

use crate::domain::ast::{About, Diagnostic, FnDecl, Item, Program, SealedField, Span};
use crate::domain::callees::{Callees, Known};
use crate::domain::changes::in_impl;
use crate::domain::code::RsfxCode;
use crate::domain::expanded_body::{CodeOfFn, Location, SourcePlace, TextKind};
use crate::domain::generated_items::CodeText;
use crate::domain::macro_args::{MacroArgs, Matches, macro_args, matches_args, std_macro};
use crate::domain::macros::{Definition, MacroId, Source, is_quote};
use crate::domain::parser::{is_seal_fields, seal_fields};
use crate::domain::pattern::field_at;
use crate::domain::scopes::{Namespace, Scopes};
use crate::domain::symbols::{
    Declaration, Home, Imports, Placed, Shape, Symbols, Ty, contracts_with_args, head_of,
    is_within, names_of, params_of, submodule,
};
use crate::domain::types::{self, Asking, BodyTypes, RANGE, Returns, member};
use crate::domain::word::{Word, joined};

/// A field of a struct, identified by the module that declares the struct.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct FieldKey {
    module: String,
    type_name: Word,
    field: Word,
}

/// The sealed fields, each with the module it is restricted to.
type Seals = BTreeMap<FieldKey, String>;

/// Enforce `#[seal_fields(..)]` across the program. The code that is checked is that of `written`,
/// whose macro calls are not expanded, and `callees` is about the expanded program, of the same
/// symbols.
///
/// Only what a call returns is asked of `callees`. A function that a macro call among the items of
/// a module generates is, as in `rustc`, the same function, called by the same name, so it may tell
/// the type of a value ([`Known::Written`] says where it does not). Which module some code counts as
/// code of stays that of `written`.
pub(crate) fn check_seal_fields(
    written: &Program,
    callees: &Callees<'_>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let symbols = callees.symbols();
    let mut seals = Seals::new();
    let mut conflicting = BTreeSet::new();
    read_seals(
        written,
        "",
        symbols,
        &mut seals,
        &mut conflicting,
        diagnostics,
    );
    // A field that two modules seal is sealed to neither.
    seals.retain(|key, _| !conflicting.contains(key));
    if seals.is_empty() {
        return;
    }
    let (code, _) = symbols.code_of(written);
    let mut check = Check {
        seals: &seals,
        symbols,
        callees,
        judged: Judged::default(),
        diagnostics,
    };
    for placed in code.iter().filter(|placed| !placed.is_contract) {
        check.code(placed, TextKind::Body);
        for (number, contract) in contracts_with_args(placed).iter().enumerate() {
            check.code(contract, TextKind::Contract(number));
        }
    }
    check.declarations(written, "");
    check.macros(written, "");
}

// ---- the attribute ----

fn read_seals(
    program: &Program,
    module: &str,
    symbols: &Symbols,
    seals: &mut Seals,
    conflicting: &mut BTreeSet<FieldKey>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let file = symbols.file_of(module);
    let mut report = |about: About, message: String, line: usize| {
        let diagnostic = Diagnostic::new(RsfxCode::E0413, message, line);
        diagnostics.push(diagnostic.in_file(file).about(about));
    };
    for item in &program.items {
        for line in misplaced(item) {
            let message = "`#[seal_fields(..)]` is only allowed on a `mod`".to_string();
            report(About::Code, message, line);
        }
        let Item::ModInline {
            name,
            contract,
            span,
            ..
        } = item
        else {
            continue;
        };
        let owner = submodule(module, name.key());
        for sealed in &contract.seal_fields {
            let fields = match sealed {
                Ok(fields) => fields,
                Err(why) => {
                    let message = format!(
                        "module `{owner}` has a malformed `#[seal_fields(..)]`: {why}; write `#[seal_fields(Type::field)]`"
                    );
                    report(About::Code, message, span.line);
                    continue;
                }
            };
            for sealed in fields {
                match key_of(sealed, &owner, symbols) {
                    Ok(key) => {
                        let first = seals.entry(key.clone()).or_insert_with(|| owner.clone());
                        if *first != owner {
                            let message = format!(
                                "modules `{first}` and `{owner}` both seal `{}::{}`: only one module can seal a field",
                                key.type_name.written(),
                                key.field.written()
                            );
                            report(About::Code, message, span.line);
                            conflicting.insert(key);
                        }
                    }
                    Err(why) => {
                        let message = format!(
                            "module `{owner}` seals `{}::{}`, but {why}",
                            joined(&sealed.of),
                            sealed.field.written()
                        );
                        report(About::Name, message, span.line);
                    }
                }
            }
        }
    }
    for item in &program.items {
        if let Item::ModInline { name, program, .. } = item {
            let inner = submodule(module, name.key());
            read_seals(program, &inner, symbols, seals, conflicting, diagnostics);
        }
    }
}

/// Resolves the field that a `#[seal_fields(..)]` of `owner` names, or returns why it names none.
fn key_of(sealed: &SealedField, owner: &str, symbols: &Symbols) -> Result<FieldKey, String> {
    let shown = joined(&sealed.of);
    let home = symbols.home_of(&sealed.of, owner, &Imports::default());
    let Home::Own { module, name } = home else {
        return Err(format!(
            "`{shown}` does not resolve to a struct of the program from inside the module"
        ));
    };
    let Some(fields) = symbols.fields_at(&module, &name) else {
        return Err(format!("`{shown}` is not a struct"));
    };
    if !fields.contains(&sealed.field) {
        let field = sealed.field.written();
        return Err(format!("the struct has no field `{field}`"));
    }
    Ok(FieldKey {
        module,
        type_name: name,
        field: sealed.field.clone(),
    })
}

/// Returns the lines of the `#[seal_fields(..)]`s on items that are not modules.
fn misplaced(item: &Item) -> Vec<usize> {
    struct Attrs(Vec<usize>);
    impl<'ast> Visit<'ast> for Attrs {
        fn visit_attribute(&mut self, attr: &'ast syn::Attribute) {
            if is_seal_fields(attr) {
                self.0.push(attr.span().start().line);
            }
        }
    }
    let of_fn = |func: &FnDecl| -> Vec<usize> {
        let sealing = func.attrs.iter().filter(|a| seal_fields(&a.text).is_some());
        sealing.map(|attr| attr.span.line).collect()
    };
    let in_text = |text: &str, span: &Span| -> Vec<usize> {
        let mut attrs = Attrs(Vec::new());
        if let Ok(file) = syn::parse_str::<syn::File>(text) {
            attrs.visit_file(&file);
        }
        attrs.0.iter().map(|line| span.line + line - 1).collect()
    };
    match item {
        Item::Function(func) => of_fn(func),
        Item::ImplBlock(block) => {
            let of_block = in_text(&format!("{} {{}}", block.header), &block.span);
            let of_methods = block.methods.iter().flat_map(of_fn);
            of_block.into_iter().chain(of_methods).collect()
        }
        Item::RawRust { text, span, .. } => in_text(text, span),
        Item::LinearStruct(decl, _) | Item::EffectStruct(decl) => {
            in_text(&decl.raw_struct, &decl.span)
        }
        _ => Vec::new(),
    }
}

// ---- the code ----

/// What the bodies tell of the rules of the macros of modules.
#[derive(Default)]
struct Judged {
    /// The tokens in them that are checked in the place of a call, each as [`Source::Rules`].
    tokens: BTreeSet<Source>,
    /// The macros whose rules the code of a call that stays, or of one that no body, contract or
    /// value has, may be from.
    unexpanded: BTreeSet<MacroId>,
}

impl Judged {
    /// The tokens in the rules of a macro that need no further check, by their position in the text
    /// that defines it. `definitions` are the ones that it may be.
    fn in_rules(&self, definitions: &[Rc<Definition>]) -> BTreeSet<usize> {
        let mut all = BTreeSet::new();
        for definition in definitions {
            if self.unexpanded.contains(definition.id()) {
                return BTreeSet::new();
            }
            for (at, defined_at) in definition.positions() {
                let written = definition.written(at, 0);
                if written.is_some_and(|written| self.tokens.contains(&written.source())) {
                    all.insert(defined_at);
                }
            }
        }
        all
    }
}

/// The check of the code of a program.
struct Check<'c, 'p> {
    seals: &'c Seals,
    symbols: &'c Symbols,
    callees: &'c Callees<'p>,
    judged: Judged,
    diagnostics: &'c mut Vec<Diagnostic>,
}

impl Check<'_, '_> {
    /// Checks a function body, the value of a `const` or a `static`, or a contract.
    fn code(&mut self, placed: &Placed<'_>, kind: TextKind) {
        let (seals, symbols) = (self.seals, self.symbols);
        // A text that cannot be parsed is reported elsewhere.
        let Some(code) = symbols.expanded_body(placed) else {
            return;
        };
        let module = &placed.module;
        let unexpanded = symbols.macros_of_calls(&code, module);
        let unexpanded: BTreeSet<MacroId> = unexpanded.iter().map(|one| one.id().clone()).collect();
        self.judged.unexpanded.extend(unexpanded.iter().cloned());
        self.judged.tokens.extend(code.map.tokens_of_macros());
        let mut of_macros = code.map.macros().filter_map(|one| one.module.as_deref());
        if can_access_all(module, seals) && of_macros.all(|one| can_access_all(one, seals)) {
            return;
        }
        let func = &*placed.func;
        let text = CodeOfFn::new(placed, Rc::clone(&code), kind);
        let returns = Returns::Callees(Asking::new(self.callees, Known::Written));
        let mut scan = Scan {
            seals,
            symbols,
            module,
            owner: placed.owner_type(),
            scopes: Scopes::new(symbols, module, code.text()),
            reading: types::infer_expanded(&code, placed, symbols, returns),
            text: Text::Head(&text),
            subject: if placed.nameless {
                format!("the value of `{}`", func.name.written())
            } else {
                format!("function `{}`", func.name.written())
            },
            unexpanded: &unexpanded,
            sources: OnceCell::new(),
            judged: BTreeSet::new(),
            reported: BTreeMap::new(),
        };
        if !placed.is_contract {
            // What the body declares is not in scope in the signature.
            for param in &params_of(func).typed {
                scan.visit_pat(&param.pat);
            }
        }
        scan.text = Text::Code(&text);
        scan.visit_block(&code.body.block);
        scan.finish(self.diagnostics);
    }

    /// Records the macros that the calls outside every body, contract and value lead to, as in a
    /// type, a discriminant or a signature: no rule is checked at such a call.
    fn declarations(&mut self, program: &Program, module: &str) {
        for item in &program.items {
            let texts = match item {
                Item::Function(func) => vec![head_of(func)],
                Item::ImplBlock(block) => {
                    let header = format!("{} {{}}", block.header);
                    let methods = block.methods.iter().map(head_of);
                    let members = block.raw_items.iter().map(|member| in_impl(&member.text));
                    std::iter::once(header)
                        .chain(methods)
                        .chain(members)
                        .collect()
                }
                Item::RawRust { text, .. } => vec![text.clone()],
                Item::EffectTrait(decl) => vec![decl.raw_trait.clone()],
                Item::LinearStruct(decl, _) | Item::EffectStruct(decl) => {
                    vec![decl.raw_struct.clone()]
                }
                Item::ModInline { name, program, .. } => {
                    self.declarations(program, &submodule(module, name.key()));
                    continue;
                }
                Item::ModDecl { .. } | Item::EffectAlias(_) => continue,
            };
            for text in texts {
                // A text that cannot be parsed is reported elsewhere.
                let Ok(file) = syn::parse_str::<syn::File>(&text) else {
                    continue;
                };
                let mut outside = OutsideCode::default();
                outside.visit_file(&file);
                for tokens in outside.0 {
                    let macros = self.symbols.macros_of_tokens(tokens, module);
                    let ids = macros.iter().map(|one| one.id().clone());
                    self.judged.unexpanded.extend(ids);
                }
            }
        }
    }

    /// Checks the rules of each macro of a module as code of that module, as far as no body has them
    /// in the place of a call. A macro defined inside a function is checked with the function.
    fn macros(&mut self, program: &Program, module: &str) {
        let (seals, symbols) = (self.seals, self.symbols);
        for item in &program.items {
            match item {
                Item::RawRust { text, span, .. } if !can_access_all(module, seals) => {
                    let items = syn::parse_str::<syn::File>(text).map(|file| file.items);
                    for item in items.unwrap_or_default() {
                        let syn::Item::Macro(item) = item else {
                            continue;
                        };
                        let Some(name) = &item.ident else { continue };
                        let rules = &item.mac.tokens;
                        let definitions = symbols.definitions_at(module, &Word::of(name), rules);
                        let mut scan = Scan {
                            seals,
                            symbols,
                            module,
                            owner: None,
                            scopes: Scopes::new(symbols, module, CodeText::without_calls()),
                            reading: BodyTypes::default(),
                            text: Text::Rules(span.line),
                            subject: format!("macro `{}`", Word::of(name).written()),
                            unexpanded: &self.judged.unexpanded,
                            sources: OnceCell::new(),
                            judged: self.judged.in_rules(&definitions),
                            reported: BTreeMap::new(),
                        };
                        scan.tokens(rules.clone());
                        scan.finish(self.diagnostics);
                    }
                }
                Item::ModInline { name, program, .. } => {
                    let inner = submodule(module, name.key());
                    self.macros(program, &inner);
                }
                _ => {}
            }
        }
    }
}

/// The expressions of some items that are in no body, contract or value, and the macro calls in
/// their types and patterns. A call among the items is not among them: it is checked as code.
#[derive(Default)]
struct OutsideCode(Vec<TokenStream>);

impl<'ast> Visit<'ast> for OutsideCode {
    fn visit_expr(&mut self, expr: &'ast Expr) {
        self.0.push(expr.to_token_stream());
    }

    fn visit_macro(&mut self, mac: &'ast syn::Macro) {
        self.0.push(mac.to_token_stream());
    }

    fn visit_item_fn(&mut self, item: &'ast syn::ItemFn) {
        self.visit_signature(&item.sig);
    }

    fn visit_impl_item_fn(&mut self, item: &'ast syn::ImplItemFn) {
        self.visit_signature(&item.sig);
    }

    fn visit_trait_item_fn(&mut self, item: &'ast syn::TraitItemFn) {
        self.visit_signature(&item.sig);
    }

    fn visit_item_const(&mut self, item: &'ast syn::ItemConst) {
        self.visit_type(&item.ty);
    }

    fn visit_item_static(&mut self, item: &'ast syn::ItemStatic) {
        self.visit_type(&item.ty);
    }

    fn visit_impl_item_const(&mut self, item: &'ast syn::ImplItemConst) {
        self.visit_type(&item.ty);
    }

    fn visit_trait_item_const(&mut self, item: &'ast syn::TraitItemConst) {
        self.visit_type(&item.ty);
    }

    fn visit_item_macro(&mut self, _: &'ast syn::ItemMacro) {}

    fn visit_impl_item_macro(&mut self, _: &'ast syn::ImplItemMacro) {}

    fn visit_trait_item_macro(&mut self, _: &'ast syn::TraitItemMacro) {}

    fn visit_attribute(&mut self, _: &'ast syn::Attribute) {}
}

fn can_access_all(module: &str, seals: &Seals) -> bool {
    seals.values().all(|owner| is_within(module, owner))
}

/// The module of some code, as the diagnostics show it.
fn shown_module(module: &str) -> String {
    if module.is_empty() {
        "the crate root".to_string()
    } else {
        format!("module `{module}`")
    }
}

/// The text that is scanned.
#[derive(Clone, Copy)]
enum Text<'a> {
    /// The parameters of the function.
    Head(&'a CodeOfFn),
    /// Its body, or a contract or a value.
    Code(&'a CodeOfFn),
    /// The rules of a macro of a module, in a text that starts on this line.
    Rules(usize),
}

/// Whether an accessed field is sealed against this module.
enum Sealing<'a> {
    /// It is: the field, and the module it is sealed to.
    Sealed(&'a FieldKey, &'a str),
    Other,
    Unknown,
}

/// Why rsfx does not know which struct a field belongs to.
#[derive(Clone, Copy)]
enum Unsure {
    /// `x.field`: the type of `x` is unknown.
    Value,
    /// `Name { field, .. }`: the name is unresolved.
    Pattern,
    /// The access is in the input or the definition of a macro.
    Macro,
}

/// A field that a pattern, or a destructuring assignee, uses.
struct Used {
    field: Word,
    /// Where a diagnostic about it points.
    at: ProcSpan,
    /// The token that selects the field, whose module is the one that uses it: the name of the
    /// field, or for one that is selected by its position, the `(` around the parts.
    by: ProcSpan,
}

impl Used {
    fn by_name(name: &syn::Member) -> Self {
        let span = name.span();
        Self {
            field: member(name),
            at: span,
            by: span,
        }
    }
}

struct Scan<'a> {
    seals: &'a Seals,
    symbols: &'a Symbols,
    module: &'a str,
    /// The type that `Self` refers to.
    owner: Option<Ty>,
    /// The blocks and the `mod`s of the body around the current place.
    scopes: Scopes<'a>,
    reading: BodyTypes,
    text: Text<'a>,
    /// The name of the code, as the diagnostics show it.
    subject: String,
    /// The macros whose rules the code of a call that stays may be from.
    unexpanded: &'a BTreeSet<MacroId>,
    /// [`ExpandedBody::sources_of_code`](crate::domain::expanded_body::ExpandedBody::sources_of_code)
    sources: OnceCell<BTreeSet<Source>>,
    /// The positions of the tokens in the rules of a macro that are checked in the place of a call.
    judged: BTreeSet<usize>,
    /// The diagnostics to report, each with the places that it is about.
    reported: BTreeMap<Report, BTreeSet<(TextKind, SourcePlace)>>,
}

/// A diagnostic. Equal ones are reported once per line.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Report {
    line: usize,
    /// Whether it is an error.
    is_sure: bool,
    message: String,
    /// The macro to name, if the message does not.
    macro_name: Option<String>,
}

impl<'a> Scan<'a> {
    fn finish(self, diagnostics: &mut Vec<Diagnostic>) {
        let file = self.symbols.file_of(self.module);
        let sure = self.reported.iter().filter(|(report, _)| report.is_sure);
        let sure: BTreeSet<_> = sure.flat_map(|(_, places)| places).copied().collect();
        for (report, places) in self.reported {
            // The error at the same place says more than the warning.
            if !report.is_sure && places.is_subset(&sure) {
                continue;
            }
            let code = match report.is_sure {
                true => RsfxCode::E0412,
                false => RsfxCode::W0405,
            };
            let diagnostic = Diagnostic::new(code, report.message, report.line);
            let mut diagnostic = diagnostic.in_file(file);
            diagnostic.name_macro(report.macro_name.as_deref());
            diagnostics.push(diagnostic);
        }
    }

    fn location(&self, span: ProcSpan) -> Location {
        let at = span.byte_range().start;
        match self.text {
            Text::Head(code) => code.location_in_head(at),
            Text::Code(code) => code.location(at),
            Text::Rules(first_line) => Location {
                line: first_line + span.start().line.saturating_sub(1),
                macro_name: None,
                place: (TextKind::Body, SourcePlace::Body(at)),
            },
        }
    }

    /// The macro of a module whose rules have this token of a body.
    fn macro_of(&self, span: ProcSpan) -> Option<&'a Definition> {
        match self.text {
            Text::Code(code) => code.code().map.macro_of(span.byte_range().start),
            Text::Head(_) | Text::Rules(_) => None,
        }
    }

    /// The module that this token belongs to.
    fn module_of(&self, span: ProcSpan) -> &'a str {
        let module = match self.text {
            Text::Code(code) => code.code().map.module_of(span.byte_range().start),
            Text::Head(_) | Text::Rules(_) => None,
        };
        module.unwrap_or(self.module)
    }

    /// The seals that forbid access from this module.
    fn inaccessible(&self, module: &str) -> impl Iterator<Item = (&'a FieldKey, &'a str)> {
        self.seals
            .iter()
            .map(|(key, owner)| (key, owner.as_str()))
            .filter(move |(_, owner)| !is_within(module, owner))
    }

    /// Records a diagnostic about a field that is used at `at`, by the token at `by`
    /// ([`Used`]): its code, and then `problem`.
    fn report(&mut self, is_sure: bool, problem: &str, at: ProcSpan, by: ProcSpan) {
        let Location {
            line,
            macro_name,
            place,
        } = self.location(at);
        let macro_name = match self.text {
            Text::Code(code) => code.selector_macro(by.byte_range().start),
            Text::Head(_) | Text::Rules(_) => macro_name,
        };
        let (message, macro_name) = match self.macro_of(by) {
            Some(one) => {
                let (name, module) = (one.name(), shown_module(self.module_of(by)));
                let subject = &self.subject;
                let name = name.written();
                let message = format!("macro `{name}` in {module}, called in {subject}, {problem}");
                (message, None)
            }
            None => {
                let module = shown_module(self.module);
                let message = format!("{} in {module} {problem}", self.subject);
                (message, macro_name)
            }
        };
        let report = Report {
            line,
            is_sure,
            message,
            macro_name,
        };
        self.reported.entry(report).or_default().insert(place);
    }

    fn report_sealed(&mut self, key: &FieldKey, owner: &str, at: ProcSpan, by: ProcSpan) {
        let problem = format!(
            "uses the field `{}::{}`, which `#[seal_fields(..)]` restricts to module `{owner}`",
            key.type_name.written(),
            key.field.written()
        );
        self.report(true, &problem, at, by);
    }

    /// Records a warning for a field that has the name of a sealed one, of a struct that is
    /// unknown.
    fn unsure(&mut self, field: &Word, why: Unsure, at: ProcSpan, by: ProcSpan) {
        let all: Vec<_> = self
            .inaccessible(self.module_of(by))
            .filter(|(key, _)| key.field == *field)
            .collect();
        for (key, owner) in all {
            let hint = match why {
                Unsure::Value => {
                    "rsfx cannot infer the type of the value; add a type annotation (`let x: Type = ..`)"
                }
                Unsure::Pattern => {
                    "rsfx cannot resolve the type of the pattern; import it with `use`"
                }
                Unsure::Macro => {
                    "rsfx cannot determine how the macro uses it; move the field access out of the macro"
                }
            };
            let problem = format!(
                "may use the field `{}::{}`, which `#[seal_fields(..)]` restricts to module `{owner}`: {hint}",
                key.type_name.written(),
                field.written()
            );
            self.report(false, &problem, at, by);
        }
    }

    /// The same for a field among tokens that are not parsed as code.
    fn unsure_in_tokens(&mut self, field: &Word, span: ProcSpan) {
        if !self.judged.contains(&span.byte_range().start) {
            self.unsure(field, Unsure::Macro, span, span);
        }
    }

    /// Whether `field` of the type that is declared at `home` is sealed against the module `from`.
    fn sealing_in(&self, home: &Home, field: &Word, from: &str) -> Sealing<'a> {
        match home {
            Home::Own { module, name } => {
                let mut inaccessible = self.inaccessible(from);
                if let Some((key, owner)) = inaccessible.find(|(key, _)| {
                    key.module == *module && key.type_name == *name && key.field == *field
                }) {
                    return Sealing::Sealed(key, owner);
                }
            }
            Home::Body { .. } => {}
            Home::Outside => return Sealing::Other,
            Home::Unknown | Home::Written(_) | Home::Bound(_) => return Sealing::Unknown,
        }
        match self.scopes.declaration(home) {
            Some(Declaration::Struct(fields)) if fields.names.contains(field) => Sealing::Other,
            // The field is reached through a `Deref`, to an unknown type.
            _ => Sealing::Unknown,
        }
    }

    /// Whether `field` of a value of this type is sealed against the module `from`.
    fn sealing_of(&self, ty: Option<&Ty>, field: &Word, from: &str) -> Sealing<'a> {
        let Some(ty) = ty.map(Ty::pointee) else {
            return Sealing::Unknown;
        };
        if ty.is_tuple() || ty.name == RANGE {
            return Sealing::Other;
        }
        // A type of another crate may dereference to its type argument, as a lock guard does.
        let holds_sealed = |arg| self.holds_sealed(arg, field, from);
        if ty.home == Home::Outside && ty.args.iter().any(holds_sealed) {
            return Sealing::Unknown;
        }
        self.sealing_in(&ty.home, field, from)
    }

    fn holds_sealed(&self, ty: &Ty, field: &Word, from: &str) -> bool {
        matches!(self.sealing_in(&ty.home, field, from), Sealing::Sealed(..))
            || ty
                .args
                .iter()
                .any(|arg| self.holds_sealed(arg, field, from))
    }

    /// The struct or the variant that a pattern of this path destructures.
    fn shape(&self, path: &syn::Path, namespace: Namespace) -> Shape {
        self.scopes
            .shape(&names_of(path), namespace, self.owner.as_ref())
    }

    /// Checks the fields that a pattern of `path`, which names `shape`, destructures.
    fn check_destructured(&mut self, path: &syn::Path, shape: &Shape, fields: Vec<Used>) {
        for Used { field, at, by } in fields {
            let from = self.module_of(by);
            match shape {
                Shape::Struct(home) => {
                    if let Sealing::Sealed(key, owner) = self.sealing_in(home, &field, from) {
                        self.report_sealed(key, owner, at, by);
                    }
                }
                Shape::Unknown if self.may_be_sealed(path, &field, from) => {
                    self.unsure(&field, Unsure::Pattern, at, by);
                }
                Shape::Variant { .. } | Shape::Other | Shape::Unknown => {}
            }
        }
    }

    /// Whether an unresolved path has the name of the struct of a field that is sealed against the
    /// module `from`.
    fn may_be_sealed(&self, path: &syn::Path, field: &Word, from: &str) -> bool {
        let names = names_of(path);
        let Some(last) = names.last() else {
            return false;
        };
        let mut inaccessible = self.inaccessible(from);
        inaccessible
            .any(|(key, _)| key.field == *field && (*last == key.type_name || last == "Self"))
    }

    /// Checks the fields that a pattern of a tuple struct uses, by position; a position after `..`
    /// is counted from the end. `paren` is the `(` around the parts.
    fn check_positional<'p, T: Spanned + 'p>(
        &mut self,
        path: &syn::Path,
        paren: ProcSpan,
        parts: impl Iterator<Item = &'p T>,
        kind: impl Fn(&T) -> Part,
    ) {
        let shape = self.shape(path, Namespace::Value);
        let parts: Vec<_> = parts.map(|part| (kind(part), part.span())).collect();
        let rest = parts.iter().position(|(kind, _)| *kind == Part::Rest);
        let declaration = match &shape {
            Shape::Struct(home) => self.scopes.declaration(home),
            Shape::Variant { .. } | Shape::Other | Shape::Unknown => None,
        };
        let count = match declaration {
            Some(Declaration::Struct(fields)) => fields.names.len(),
            _ => parts.len() - usize::from(rest.is_some()),
        };
        let used = parts.iter().enumerate();
        let used = used
            .filter(|(_, (kind, _))| *kind == Part::Used)
            .map(|(at, (_, span))| Used {
                field: Word::from_source(&field_at(at, rest, parts.len(), count).to_string()),
                at: *span,
                by: paren,
            })
            .collect();
        self.check_destructured(path, &shape, used);
    }

    /// Checks a destructuring assignee (the left side of `Attr { text, .. } = a`), or the same
    /// syntax where a macro takes a pattern.
    fn check_assignee(&mut self, expr: &Expr) {
        match expr {
            Expr::Struct(literal) => {
                let used = literal
                    .fields
                    .iter()
                    .filter(|f| !matches!(f.expr, Expr::Infer(_)));
                let used = used.map(|f| Used::by_name(&f.member));
                let shape = self.shape(&literal.path, Namespace::Type);
                self.check_destructured(&literal.path, &shape, used.collect());
                literal
                    .fields
                    .iter()
                    .for_each(|f| self.check_assignee(&f.expr));
            }
            Expr::Call(call) => {
                if let Expr::Path(path) = &*call.func {
                    let paren = call.paren_token.span.open();
                    let kind = |arg: &Expr| match arg {
                        Expr::Infer(_) => Part::Wild,
                        Expr::Range(range) if range.start.is_none() && range.end.is_none() => {
                            Part::Rest
                        }
                        _ => Part::Used,
                    };
                    self.check_positional(&path.path, paren, call.args.iter(), kind);
                }
                call.args.iter().for_each(|arg| self.check_assignee(arg));
            }
            Expr::Tuple(parts) => parts
                .elems
                .iter()
                .for_each(|part| self.check_assignee(part)),
            Expr::Array(parts) => parts
                .elems
                .iter()
                .for_each(|part| self.check_assignee(part)),
            Expr::Paren(inner) => self.check_assignee(&inner.expr),
            _ => self.visit_expr(expr),
        }
    }

    /// Checks the rules of a macro that is defined in the text, as far as no call has them in its
    /// place.
    fn rules(&mut self, name: &syn::Ident, rules: &TokenStream) {
        let definition = Definition::in_body(name, rules);
        if let Text::Code(code) = self.text
            && !self.unexpanded.contains(definition.id())
        {
            let code = code.code();
            let sources = self.sources.get_or_init(|| code.sources_of_code());
            let is_judged = |at: &usize| {
                let written = code.map.written(*at);
                written.is_some_and(|written| sources.contains(&written.source()))
            };
            let positions = definition.positions().map(|(_, at)| at);
            self.judged = positions.filter(is_judged).collect();
        }
        self.tokens(rules.clone());
        self.judged.clear();
    }

    /// Checks tokens that are not parsed as code, for `.field` and `Type { .. field .. }`.
    fn tokens(&mut self, tokens: TokenStream) {
        let tokens: Vec<TokenTree> = tokens.into_iter().collect();
        for (at, token) in tokens.iter().enumerate() {
            let next = tokens.get(at + 1);
            match token {
                TokenTree::Group(group) => self.tokens(group.stream()),
                // `..name` is a range.
                TokenTree::Punct(dot)
                    if dot.as_char() == '.'
                        && !matches!(at.checked_sub(1).map(|at| &tokens[at]), Some(TokenTree::Punct(p)) if p.as_char() == '.') =>
                {
                    let is_call = matches!(tokens.get(at + 2), Some(TokenTree::Group(group)) if group.delimiter() == Delimiter::Parenthesis)
                        || matches!((tokens.get(at + 2), tokens.get(at + 3)), (Some(TokenTree::Punct(a)), Some(TokenTree::Punct(b))) if a.as_char() == ':' && b.as_char() == ':');
                    match next {
                        Some(TokenTree::Ident(field)) if !is_call => {
                            self.unsure_in_tokens(&Word::of(field), field.span());
                        }
                        // The lexer reads the `0.1` of `x.0.1` as one literal.
                        Some(TokenTree::Literal(number)) => {
                            for field in number.to_string().split('.') {
                                self.unsure_in_tokens(&Word::from_source(field), number.span());
                            }
                        }
                        _ => {}
                    }
                }
                TokenTree::Ident(name) => {
                    let Some(TokenTree::Group(group)) = next else {
                        continue;
                    };
                    if group.delimiter() == Delimiter::Brace {
                        for token in group.stream() {
                            if let TokenTree::Ident(field) = token
                                && self.inaccessible(self.module_of(field.span())).any(
                                    |(key, _)| {
                                        Word::of(&field) == key.field
                                            && Word::of(name) == key.type_name
                                    },
                                )
                            {
                                self.unsure_in_tokens(&Word::of(&field), field.span());
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }
}

/// A part of the pattern of a tuple struct.
#[derive(PartialEq, Eq)]
enum Part {
    Used,
    /// `_`
    Wild,
    /// `..`
    Rest,
}

/// Whether this macro of the standard library takes only expressions, no patterns.
pub(crate) fn takes_values(name: &str) -> bool {
    std_macro(name).is_some_and(|known| known.args == MacroArgs::Values)
}

impl<'ast> Visit<'ast> for Scan<'_> {
    fn visit_block(&mut self, block: &'ast syn::Block) {
        self.scopes.enter_block(block, 0);
        syn::visit::visit_block(self, block);
        self.scopes.leave();
    }

    fn visit_item_mod(&mut self, item: &'ast syn::ItemMod) {
        if let Some((_, items)) = &item.content {
            self.scopes.enter_module(items, 0);
            syn::visit::visit_item_mod(self, item);
            self.scopes.leave();
        }
    }

    fn visit_item_impl(&mut self, item: &'ast syn::ItemImpl) {
        let owner = self.scopes.owner_in_impl(item, self.owner.as_ref());
        let outer = self.owner.replace(owner);
        syn::visit::visit_item_impl(self, item);
        self.owner = outer;
    }

    fn visit_item_trait(&mut self, item: &'ast syn::ItemTrait) {
        let outer = self.owner.replace(self.scopes.owner_in_trait(item));
        syn::visit::visit_item_trait(self, item);
        self.owner = outer;
    }

    fn visit_item_macro(&mut self, item: &'ast syn::ItemMacro) {
        match &item.ident {
            Some(name) => self.rules(name, &item.mac.tokens),
            None => syn::visit::visit_item_macro(self, item),
        }
    }

    fn visit_expr_field(&mut self, expr: &'ast syn::ExprField) {
        // First, so that the blocks in it are entered: one may declare the type of its value.
        syn::visit::visit_expr_field(self, expr);
        let field = member(&expr.member);
        let span = expr.member.span();
        let ty = self.reading.expr(&expr.base);
        match self.sealing_of(ty, &field, self.module_of(span)) {
            Sealing::Sealed(key, owner) => self.report_sealed(key, owner, span, span),
            Sealing::Unknown => self.unsure(&field, Unsure::Value, span, span),
            Sealing::Other => {}
        }
    }

    fn visit_pat_struct(&mut self, pat: &'ast syn::PatStruct) {
        let used = pat.fields.iter();
        let used = used.filter(|field| !matches!(*field.pat, Pat::Wild(_)));
        let used = used.map(|field| Used::by_name(&field.member));
        let shape = self.shape(&pat.path, Namespace::Type);
        self.check_destructured(&pat.path, &shape, used.collect());
        syn::visit::visit_pat_struct(self, pat);
    }

    fn visit_pat_tuple_struct(&mut self, pat: &'ast syn::PatTupleStruct) {
        let paren = pat.paren_token.span.open();
        let kind = |part: &Pat| match part {
            Pat::Wild(_) => Part::Wild,
            Pat::Rest(_) => Part::Rest,
            _ => Part::Used,
        };
        self.check_positional(&pat.path, paren, pat.elems.iter(), kind);
        syn::visit::visit_pat_tuple_struct(self, pat);
    }

    fn visit_expr_assign(&mut self, expr: &'ast syn::ExprAssign) {
        self.check_assignee(&expr.left);
        self.visit_expr(&expr.right);
    }

    fn visit_expr_struct(&mut self, expr: &'ast syn::ExprStruct) {
        // `Attr { text, .. }` with nothing after the `..` is an assignee, not a constructor.
        if expr.dot2_token.is_some() && expr.rest.is_none() {
            self.check_assignee(&Expr::Struct(expr.clone()));
        } else {
            syn::visit::visit_expr_struct(self, expr);
        }
    }

    fn visit_macro(&mut self, mac: &'ast syn::Macro) {
        let name = mac.path.segments.last();
        let name = name.map(|last| Word::of(&last.ident)).unwrap_or_default();
        if is_quote(name.key()) {
            return;
        }
        if name == "matches"
            && let Some(Matches { value, pat, guard }) = matches_args(mac)
        {
            self.visit_expr(&value);
            self.visit_pat(&pat);
            guard.iter().for_each(|guard| self.visit_expr(guard));
            return;
        }
        match macro_args(name.key(), mac) {
            Some(args) if takes_values(name.key()) => {
                args.iter().for_each(|arg| self.visit_expr(arg))
            }
            Some(args) => {
                for arg in &args {
                    self.visit_expr(arg);
                    // The macro may use the argument as a pattern, or as a value to construct.
                    if let Expr::Struct(literal) = arg
                        && literal.dot2_token.is_none()
                    {
                        self.tokens(literal.to_token_stream());
                    }
                }
            }
            None => self.tokens(mac.tokens.clone()),
        }
    }
}
