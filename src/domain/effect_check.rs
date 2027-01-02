use std::cell::LazyCell;
use std::collections::{BTreeMap, BTreeSet};

use quote::{ToTokens, format_ident, quote};
use syn::visit_mut::VisitMut;

use crate::domain::ast::{
    About, ContractKind, Diagnostic, Effect, EffectSet, EffectTraitDecl, Item, Mark, Misused,
    MockOf, Olds, Program, StateTransition, StructDecl, UnresolvedEffect,
};
use crate::domain::body::parse_body;
use crate::domain::callees::Callees;
use crate::domain::cfg::KnownCfg;
use crate::domain::code::RsfxCode;
use crate::domain::contract_check::{ContractSubstance, VacuousReason, classify_contract};
use crate::domain::deps::check_deps;
use crate::domain::expanded_body::warn_unread;
use crate::domain::flow::analyze;
use crate::domain::generated_items::{CodeText, unexpanded_in};
use crate::domain::generators::{Generators, has_generator};
use crate::domain::ghost::check_ghosts;
use crate::domain::lower::{CoversIn, body_in_closure, checked_after};
use crate::domain::macros::{Configured, Unexpanded};
use crate::domain::module_contract::{check_module_contracts, check_port_params, effect_ceilings};
use crate::domain::no_alloc::check_no_alloc;
use crate::domain::no_swallow::check_no_swallow;
use crate::domain::no_wildcard_match::check_no_wildcard_match;
use crate::domain::owned::check_owned;
use crate::domain::seal_fields::check_seal_fields;
use crate::domain::symbols::{Home, Open, Placed, Symbols, Ty, names_of, submodule};
use crate::domain::trait_impls::{StdTrait, TraitImpl, derived_by, impls_for_linear};
use crate::domain::type_decls::TypeDecls;
use crate::domain::word::{Word, text_key};

/// Verify effect containment, STM isolation, linear resource consumption (1-to-1), that a
/// `#[linear(ghost)]` holds nothing at run time ([`ghost`](crate::domain::ghost)),
/// graded effect counts (`Effect[n]`), indexed effect state transitions (`Effect(A -> B)`),
/// the static contract attributes ([`no_alloc`](crate::domain::no_alloc),
/// [`no_swallow`](crate::domain::no_swallow),
/// [`no_wildcard_match`](crate::domain::no_wildcard_match)),
/// that each `#[generator]` can be used ([`generators`](crate::domain::generators)),
/// and vacuous contract warnings ([`W0401`](crate::domain::code::RsfxCode::W0401):
/// `requires`/`ensures`/`covers` that are always `true`,
/// `requires false` and `covers false`, those that reference no parameter, `self`, `const` generic,
/// or `result`, and a `covers` that references only the verdict of a `#[property]`).
///
/// If [`effects_declared_twice`] reports anything, only those diagnostics are returned. `program` is
/// already stripped for the configuration `cfg`, if there is one ([`Configured::of`]).
pub fn check_effects_in(program: &Program, cfg: Option<&KnownCfg>) -> Vec<Diagnostic> {
    // Other diagnostics are unreliable when two effects are confused with each other.
    let conflicts = effects_declared_twice(program);
    if !conflicts.is_empty() {
        return conflicts;
    }
    let configured = Configured::of(program, cfg);
    check_with(&configured, &Symbols::of(&configured))
}

/// Checks a program without a configuration.
#[cfg(test)]
pub fn check_effects(program: &Program) -> Vec<Diagnostic> {
    check_effects_in(program, None)
}

/// Runs the checks of [`check_effects_in`] on a program without conflicting effect declarations.
pub fn check_with(configured: &Configured<'_>, symbols: &Symbols) -> Vec<Diagnostic> {
    // The expansion of a program macro is checked as code written at the place of the call.
    let program = &*configured.expanded;
    let mut diagnostics = Vec::new();
    let impls = impls_for_linear(program, symbols);
    check_linear_not_copied(program, symbols, &impls, &mut diagnostics);
    check_ghosts(program, symbols, &impls, &mut diagnostics);
    check_declared_names(program, None, &mut diagnostics);
    check_mocks(program, None, symbols, &mut diagnostics);
    if configured.written.items.iter().any(has_generator) {
        let decls = TypeDecls::of(configured);
        diagnostics.extend(Generators::of(configured, &decls, symbols).problems());
    }
    check_module_contracts(program, symbols, &mut diagnostics);
    check_owned(program, symbols, &mut diagnostics);
    // This one reads a macro as code of the module that defines it.
    check_deps(configured.written, symbols, &mut diagnostics);
    check_no_alloc(program, symbols, &mut diagnostics);
    check_no_swallow(program, symbols, &mut diagnostics);
    // What the calls of the program lead to, for the rules that ask it.
    let callees = Callees::new(program, symbols);
    check_no_wildcard_match(&callees, &mut diagnostics);
    // This one also reads a macro as code of the module that defines it.
    check_seal_fields(configured.written, &callees, &mut diagnostics);
    check_port_structs(program, None, symbols, &mut diagnostics);
    let (all_code, unreadable) = symbols.code_of(program);
    diagnostics.extend(unreadable);

    let ceilings = effect_ceilings(program);
    for placed in all_code {
        let func = &*placed.func;
        let file = symbols.file_of(&placed.module);
        let from = diagnostics.len();
        // A name of its `with` that is rejected (`with UnknownPolicy`, `with { Alias[1] }`).
        for UnresolvedEffect { name, why } in &func.unresolved {
            if let Some(why) = why.message(name.written()) {
                let message = format!(
                    "function `{}` names `{}` in its `with`, {why}",
                    func.name.written(),
                    name.written()
                );
                diagnostics.push(Diagnostic::new(RsfxCode::E0103, message, func.span.line));
            }
        }

        check_handler(&placed, symbols, &mut diagnostics);
        check_olds(&placed, &mut diagnostics);
        check_ensures(&placed, &mut diagnostics);
        check_vacuous_contracts(&placed, &mut diagnostics);
        check_port_params(&placed, symbols, &ceilings, &mut diagnostics);
        check_unexpanded(&placed, symbols, &mut diagnostics);

        // STM isolation: STM cannot mix external IO effects.
        let declared = |built_in: Effect| func.effects.iter().find(|e| e.has_name_of(&built_in));
        if let Some(stm) = declared(Effect::Stm) {
            let open = symbols.open_effects(func, &placed.module);
            let stm = symbols.shown(stm, &open);
            for eff in func.effects.iter().filter(|eff| eff.is_external_io()) {
                let eff = symbols.shown(eff, &open);
                diagnostics.push(Diagnostic::new(
                    RsfxCode::E0102,
                    format!(
                        "function `{}` declares `{stm}` together with external IO effect `{eff}`",
                        func.name.written()
                    ),
                    func.span.line,
                ));
            }
        }

        // Async / Blocking exclusion: async functions cannot declare `Blocking` directly.
        let is_async = declared(Effect::Async).is_some() || func.qualifiers.is_async;
        if is_async && let Some(blocking) = declared(Effect::Blocking) {
            let open = symbols.open_effects(func, &placed.module);
            let blocking = symbols.shown(blocking, &open);
            diagnostics.push(Diagnostic::new(
                RsfxCode::E0204,
                format!(
                    "async function `{}` declares `{blocking}`; offload blocking work via a dedicated handler",
                    func.name.written()
                ),
                func.span.line,
            ));
        }

        match analyze(&placed, symbols) {
            Ok(analysis) => {
                // With an incomplete `with`, a missing effect or `mut` cannot be determined.
                let complete = func.unresolved.is_empty();
                diagnostics.extend(analysis.diagnostics.into_iter().filter(|diagnostic| {
                    complete
                        || (diagnostic.code != RsfxCode::E0101
                            && diagnostic.code != RsfxCode::E0104)
                }));
            }
            Err(error) => {
                diagnostics.push(Diagnostic::new(
                    RsfxCode::E0001,
                    error.to_string(),
                    func.span.line,
                ));
            }
        }
        for diagnostic in &mut diagnostics[from..] {
            diagnostic.file = file.map(str::to_string);
            diagnostic.name_macro(placed.expanded_from.as_ref().map(Word::written));
            if placed.is_contract && diagnostic.code == RsfxCode::E0101 {
                diagnostic.message.push_str(
                    "; a contract may refer to the arguments and `result` only, and may use no effect",
                );
            }
        }
        warn_unread(&placed, symbols, &mut diagnostics);
    }

    diagnostics.extend(configured.unexpanded.iter().map(not_expanded));
    diagnostics
}

/// Warns ([`W0408`](crate::domain::code::RsfxCode::W0408)) about a macro call that is not expanded.
fn not_expanded(call: &Unexpanded) -> Diagnostic {
    let message = format!(
        "the call of `{}!` is not expanded, because {}: the code that it generates is not checked",
        call.name.written(),
        call.why
    );
    let diagnostic = Diagnostic::new(RsfxCode::W0408, message, call.span.line);
    let mut diagnostic = diagnostic.in_file(call.file.as_deref());
    // The message already names a macro that calls itself.
    let expanded_from = call.expanded_from.as_ref();
    diagnostic.name_macro(
        expanded_from
            .filter(|name| **name != call.name)
            .map(Word::written),
    );
    diagnostic
}

/// Warns ([`W0408`](crate::domain::code::RsfxCode::W0408)) about each macro call in a body in the
/// place of an item that is not expanded, if it may generate an item.
fn check_unexpanded(placed: &Placed<'_>, symbols: &Symbols, diagnostics: &mut Vec<Diagnostic>) {
    let func = &*placed.func;
    // A body that cannot be parsed is reported elsewhere.
    let Ok(body) = parse_body(&func.body, func.body_span.line) else {
        return;
    };
    for (call, line) in unexpanded_in(&body.block, &CodeText::of(placed, symbols)) {
        let message = format!(
            "the call of `{}!` is not expanded, because {}: what uses an item that it generates is not checked",
            call.name.written(),
            call.why
        );
        let line = func.body_span.line + line - 1;
        let mut diagnostic = Diagnostic::new(RsfxCode::W0408, message, line);
        // The message already names a macro that calls itself.
        let expanded_from = call.expanded_from.as_ref();
        diagnostic.name_macro(
            expanded_from
                .filter(|name| **name != call.name)
                .map(Word::written),
        );
        diagnostics.push(diagnostic);
    }
}

/// Reports two different `#[effect]` declarations with the same name
/// ([`E0114`](crate::domain::code::RsfxCode::E0114)), at the later one, with the location of the
/// first. `Fs` and `FS`, the names of one built-in effect, count as the same name
/// ([`Effect::parse`] parses both as that effect): a `with` and a `using` accept either name for an
/// effect declared with the other, so with two such effects the reference is ambiguous.
///
/// An effect is identified by its name alone, so information about one of the two would be applied
/// to the other. The declarations differ if they are in modules with different paths, use two
/// spellings (`Fs` and `FS`), or declare the effect differently: its operations (ignoring their
/// bodies), its supertraits, or the generics and fields of an `#[effect] struct`. Declarations that
/// are identical in all of these, as when a `#[cfg(..)]` selects one of them, are one effect. To fix
/// it, rename one effect, keep only one declaration, or make both identical where a `#[cfg(..)]`
/// selects one.
pub fn effects_declared_twice(program: &Program) -> Vec<Diagnostic> {
    // Only for the types of two operations of one name, which few programs have.
    let symbols = LazyCell::new(|| Symbols::of(&Configured::of(program, None)));
    let mut all = Vec::new();
    declared_effects(program, "", None, &mut all);
    let mut firsts: BTreeMap<Effect, &DeclaredEffect<'_>> = BTreeMap::new();
    let mut diagnostics = Vec::new();
    for later in &all {
        let first = *firsts
            .entry(Effect::parse(later.name.written()))
            .or_insert(later);
        let (name, first_name) = (later.name.written(), first.name.written());
        let is_other_name = later.name != first.name;
        let module = describe_module(&first.module);
        let location = first.location();
        let message = if is_other_name {
            format!(
                "effect `{name}` names the same built-in effect as `{first_name}`, which is declared in {module} ({location}): keep one of them"
            )
        } else if later.module != first.module {
            format!(
                "effect `{name}` is also declared in {module} ({location}): rsfx identifies an effect by its name alone, so rename one of them"
            )
        } else if later.signature != first.signature
            || !later.signature.return_types_match(&first.signature, |ty| {
                symbols.resolve_type(ty.clone(), &first.module)
            })
        {
            format!(
                "effect `{name}` has conflicting declarations in {module} ({location}): keep one of them, or make them identical where a `#[cfg(..)]` selects one"
            )
        } else {
            continue;
        };
        let diagnostic = Diagnostic::new(RsfxCode::E0114, message, later.line);
        diagnostics.push(diagnostic.in_file(later.file));
    }
    diagnostics
}

/// One `#[effect]` declaration and its location.
struct DeclaredEffect<'a> {
    name: &'a Word,
    module: String,
    file: Option<&'a str>,
    line: usize,
    signature: EffectSignature<'a>,
}

impl DeclaredEffect<'_> {
    fn location(&self) -> String {
        match self.file {
            Some(file) => format!("{file}:{}", self.line),
            None => format!("line {}", self.line),
        }
    }
}

/// The information rsfx takes from one declaration of an effect. Text that cannot be parsed (rustc
/// reports it) is compared as text.
#[derive(PartialEq)]
enum EffectSignature<'a> {
    Trait {
        ops: BTreeMap<&'a str, OpSignature<'a>>,
        supers: Result<BTreeSet<Vec<Word>>, &'a str>,
    },
    Struct(Result<PortFields, &'a str>),
}

struct OpSignature<'a> {
    takes_mut: bool,
    returns: Option<Result<Ty, &'a str>>,
    transition: Option<&'a StateTransition>,
    given: &'a EffectSet,
    unresolved: &'a [UnresolvedEffect],
}

/// Where a return type is declared is not compared: [`have_same_definitions`] does that, once it
/// is resolved.
impl PartialEq for OpSignature<'_> {
    fn eq(&self, other: &Self) -> bool {
        let same_returns = match (&self.returns, &other.returns) {
            (Some(Ok(one)), Some(Ok(other))) => one.same_shape(other),
            (Some(Err(one)), Some(Err(other))) => one == other,
            (one, other) => one.is_none() && other.is_none(),
        };
        same_returns
            && self.takes_mut == other.takes_mut
            && self.transition == other.transition
            && self.given == other.given
            && self.unresolved == other.unresolved
    }
}

#[derive(PartialEq)]
struct PortFields {
    /// The bounds of a type parameter determine which port a field of that type is.
    generics: String,
    /// The name and the type of each field.
    fields: Vec<(Option<Word>, String)>,
}

impl<'a> EffectSignature<'a> {
    fn of_trait(decl: &'a EffectTraitDecl) -> Self {
        let ops = decl.methods.iter().map(|method| {
            let returns = method.return_type.as_deref();
            let op = OpSignature {
                takes_mut: method.takes_mut,
                returns: returns.map(|text| Ty::parse_full(text).ok_or(text)),
                transition: method.transition.as_ref(),
                given: &method.effects,
                unresolved: &method.unresolved,
            };
            (method.name.key(), op)
        });
        let supers = match syn::parse_str::<syn::ItemTrait>(&decl.raw_trait) {
            Ok(read) => {
                let traits = read.supertraits.iter().filter_map(|bound| match bound {
                    syn::TypeParamBound::Trait(bound) => Some(names_of(&bound.path)),
                    _ => None,
                });
                Ok(traits.collect())
            }
            Err(_) => Err(decl.raw_trait.as_str()),
        };
        Self::Trait {
            ops: ops.collect(),
            supers,
        }
    }

    /// Whether the return types of the operations, which compare equal, refer to the same
    /// definitions in the program: two [`Ty`]s with the same name compare equal regardless of where
    /// they are defined. `resolve_type` resolves the names in a type.
    fn return_types_match(&self, other: &Self, resolve_type: impl Fn(&Ty) -> Ty) -> bool {
        let (Self::Trait { ops, .. }, Self::Trait { ops: others, .. }) = (self, other) else {
            return true;
        };
        ops.values()
            .zip(others.values())
            .all(|(op, other)| match (&op.returns, &other.returns) {
                (Some(Ok(ty)), Some(Ok(other))) => {
                    have_same_definitions(&resolve_type(ty), &resolve_type(other))
                }
                _ => true,
            })
    }

    fn of_struct(decl: &'a StructDecl) -> Self {
        let Ok(mut read) = syn::parse_str::<syn::ItemStruct>(&decl.raw_struct) else {
            return Self::Struct(Err(&decl.raw_struct));
        };
        NumberLifetimes::default().visit_item_struct_mut(&mut read);
        let (generics, bounds) = (&read.generics, &read.generics.where_clause);
        let fields = read.fields.iter().map(|field| {
            let name = field.ident.as_ref().map(Word::of);
            (name, text_key(&field.ty.to_token_stream().to_string()))
        });
        Self::Struct(Ok(PortFields {
            generics: text_key(&quote!(#generics #bounds).to_string()),
            fields: fields.collect(),
        }))
    }
}

/// Whether two resolved types, and their type arguments, refer to the same definitions in the
/// program. A type not defined in it (`io::Result`, `std::io::Result`) is identified by name alone.
fn have_same_definitions(one: &Ty, other: &Ty) -> bool {
    fn definition(ty: &Ty) -> Option<&Home> {
        Some(&ty.home).filter(|home| matches!(home, Home::Own { .. }))
    }
    definition(one) == definition(other)
        && one.args.len() == other.args.len()
        && one
            .args
            .iter()
            .zip(&other.args)
            .all(|(one, other)| have_same_definitions(one, other))
}

/// Renames each lifetime of a struct to its index in declaration order, so that `App<'a>` and
/// `App<'b>` compare equal.
#[derive(Default)]
struct NumberLifetimes(Vec<Word>);

impl VisitMut for NumberLifetimes {
    fn visit_lifetime_mut(&mut self, lifetime: &mut syn::Lifetime) {
        let name = Word::of(&lifetime.ident);
        if name == "static" || name == "_" {
            return;
        }
        // The generics are visited before the fields, so the first use is the declaration.
        let known = self.0.iter().position(|one| *one == name);
        let number = known.unwrap_or(self.0.len());
        if known.is_none() {
            self.0.push(name);
        }
        lifetime.ident = format_ident!("l{}", number);
    }
}

/// Collects the `#[effect]` declarations of a program, in source order.
fn declared_effects<'a>(
    program: &'a Program,
    module: &str,
    parent_file: Option<&'a str>,
    all: &mut Vec<DeclaredEffect<'a>>,
) {
    let file = program.file.as_deref().or(parent_file);
    for item in &program.items {
        let (name, span, signature) = match item {
            Item::EffectTrait(decl) => (&decl.name, decl.span, EffectSignature::of_trait(decl)),
            Item::EffectStruct(decl) => (&decl.name, decl.span, EffectSignature::of_struct(decl)),
            Item::ModInline { name, program, .. } => {
                declared_effects(program, &submodule(module, name.key()), file, all);
                continue;
            }
            _ => continue,
        };
        all.push(DeclaredEffect {
            name,
            module: module.to_string(),
            file,
            line: span.line,
            signature,
        });
    }
}

/// Returns the name of a module as used in a message.
fn describe_module(module: &str) -> String {
    if module.is_empty() {
        "the root of the program".to_string()
    } else {
        format!("`{module}`")
    }
}

/// A caller of a trait method sees only the `with` of the trait, so a handler must declare the same
/// `with`, and a method of any other trait must have none.
fn check_handler(placed: &Placed<'_>, symbols: &Symbols, diagnostics: &mut Vec<Diagnostic>) {
    let func = &*placed.func;
    if !placed.of_trait || placed.nameless {
        return;
    }
    let message = match &placed.handles {
        None if func.effects.is_empty() => return,
        None => format!(
            "method `{}` has a `with`, but its trait is not an `#[effect] trait`, so callers cannot see it: make the trait an `#[effect]`, or remove the `with`",
            func.name.written()
        ),
        Some(effect) => {
            let Some(op) = symbols.op(effect, &func.name) else {
                return;
            };
            // Either `with` may be incomplete.
            if !func.unresolved.is_empty() || !op.given_is_whole || op.given == func.effects {
                return;
            }
            let open = symbols.open_effects(func, &placed.module);
            format!(
                "method `{}` has `with {{ {} }}`, but `{effect}` declares it with `{{ {} }}`",
                func.name.written(),
                format_effects(&func.effects, symbols, &open),
                format_effects(&op.given, symbols, &Open::new())
            )
        }
    };
    diagnostics.push(Diagnostic::new(RsfxCode::E0109, message, func.span.line));
}

fn format_effects(effects: &EffectSet, symbols: &Symbols, open: &Open) -> String {
    let specs = effects.specs().map(|spec| {
        let mut prefix = String::new();
        let mut suffix = String::new();
        if let Some(marks) = spec.marks() {
            for mark in marks.iter() {
                match mark {
                    Mark::Mut => prefix = format!("{mark} "),
                    Mark::Grade(_) | Mark::Step(_) => suffix.push_str(&mark.to_string()),
                }
            }
        }
        format!("{prefix}{}{suffix}", symbols.shown(&spec.effect, open))
    });
    specs.collect::<Vec<_>>().join(", ")
}

/// Checks that each `#[mock(..)]` names declared effects.
fn check_mocks(
    program: &Program,
    parent_file: Option<&str>,
    symbols: &Symbols,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let file = program.file.as_deref().or(parent_file);
    for mock in &program.mocks {
        let mut about = About::Code;
        let messages: Vec<String> = match &mock.of {
            MockOf::Nothing => vec![format!(
                "`#[mock]` on `{}` names no effect: write `#[mock(Effect)]`",
                mock.ty.written()
            )],
            MockOf::Effects(names) => {
                about = About::Name;
                let unknown = names
                    .iter()
                    .filter(|name| !symbols.effects.contains_key(*name));
                unknown
                    .map(|name| {
                        format!(
                            "`{}` is marked as a mock of `{}`, which is not an `#[effect] trait`",
                            mock.ty.written(),
                            name.written()
                        )
                    })
                    .collect()
            }
            MockOf::Malformed(why) => vec![format!(
                "`#[mock(..)]` on `{}` cannot be parsed ({why}): write `#[mock(Effect)]`, or `#[mock(One, Two)]`",
                mock.ty.written()
            )],
        };
        let reports = messages.into_iter().map(|message| {
            Diagnostic::new(RsfxCode::E0103, message, mock.span.line)
                .in_file(file)
                .about(about)
        });
        diagnostics.extend(reports);
    }
    for item in &program.items {
        if let Item::ModInline { program, .. } = item {
            check_mocks(program, file, symbols, diagnostics);
        }
    }
}

/// Reports the rejected names in the `with` of each operation and in each effect alias.
fn check_declared_names(
    program: &Program,
    parent_file: Option<&str>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let file = program.file.as_deref().or(parent_file);
    for item in &program.items {
        match item {
            Item::EffectTrait(decl) => {
                for method in &decl.methods {
                    for UnresolvedEffect { name, why } in &method.unresolved {
                        if let Some(why) = why.message(name.written()) {
                            let message = format!(
                                "operation `{}::{}` names `{}` in its `with`, {why}",
                                decl.name.written(),
                                method.name.written(),
                                name.written()
                            );
                            let diagnostic =
                                Diagnostic::new(RsfxCode::E0103, message, method.span.line);
                            diagnostics.push(diagnostic.in_file(file));
                        }
                    }
                }
            }
            Item::EffectAlias(decl) => {
                for UnresolvedEffect { name, why } in &decl.unresolved {
                    if let Some(why) = why.message(name.written()) {
                        let message = format!(
                            "effect alias `{}` names `{}`, {why}",
                            decl.name.written(),
                            name.written()
                        );
                        let diagnostic = Diagnostic::new(RsfxCode::E0103, message, decl.span.line);
                        diagnostics.push(diagnostic.in_file(file));
                    }
                }
            }
            Item::ModInline { program, .. } => check_declared_names(program, file, diagnostics),
            _ => {}
        }
    }
}

/// An `#[effect] struct` is a capability for the ports it holds, so it needs at least one.
fn check_port_structs(
    program: &Program,
    parent_file: Option<&str>,
    symbols: &Symbols,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let file = program.file.as_deref().or(parent_file);
    for item in &program.items {
        match item {
            Item::EffectStruct(decl)
                if symbols
                    .held_in(&Effect::Custom(decl.name.clone()))
                    .is_empty() =>
            {
                let message = format!(
                    "`#[effect] struct {}` has no port field: none of its fields names an `#[effect] trait`",
                    decl.name.written()
                );
                let diagnostic = Diagnostic::new(RsfxCode::E0112, message, decl.span.line);
                diagnostics.push(diagnostic.in_file(file));
            }
            Item::ModInline { program, .. } => {
                check_port_structs(program, file, symbols, diagnostics);
            }
            _ => {}
        }
    }
}

/// A `#[linear]` struct that implements `Clone` or `Copy`, by `derive` or by an `impl` in `impls`,
/// could be consumed more than once.
fn check_linear_not_copied(
    program: &Program,
    symbols: &Symbols,
    impls: &[TraitImpl],
    diagnostics: &mut Vec<Diagnostic>,
) {
    check_linear_not_derived(program, "", None, symbols, diagnostics);
    for one in impls.iter().filter(|one| one.of.duplicates_value()) {
        let message = format!(
            "linear struct `{}` must not implement `{}`: its value could be used more than once",
            one.name.written(),
            one.of.name()
        );
        let diagnostic = Diagnostic::new(RsfxCode::E0202, message, one.line);
        let mut diagnostic = diagnostic.in_file(one.file.as_deref());
        diagnostic.name_macro(one.expanded_from.as_ref().map(Word::written));
        diagnostics.push(diagnostic);
    }
}

/// Checks the `derive`s of the linear structs of a module and of its nested modules.
fn check_linear_not_derived(
    program: &Program,
    module: &str,
    parent_file: Option<&str>,
    symbols: &Symbols,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let file = program.file.as_deref().or(parent_file);
    for item in &program.items {
        match item {
            Item::LinearStruct(decl, _) => {
                // rustc reports a struct that cannot be parsed.
                let read = syn::parse_str::<syn::ItemStruct>(&decl.raw_struct);
                let found = |names: &[Word]| symbols.expand(names, module);
                let has_derive = read.is_ok_and(|read| {
                    let mut derived = read
                        .attrs
                        .iter()
                        .flat_map(|attr| derived_by(&attr.meta, &found));
                    derived.any(StdTrait::duplicates_value)
                });
                if has_derive {
                    let diagnostic = Diagnostic::new(
                        RsfxCode::E0202,
                        format!(
                            "linear struct `{}` must not derive `Clone` or `Copy`",
                            decl.name.written()
                        ),
                        decl.span.line,
                    );
                    diagnostics.push(diagnostic.in_file(file));
                }
            }
            Item::ModInline { name, program, .. } => {
                let module = submodule(module, name.key());
                check_linear_not_derived(program, &module, file, symbols, diagnostics);
            }
            _ => {}
        }
    }
}

/// Reports each `old(..)` that denotes no value from before the call
/// ([`old`](crate::domain::old)).
fn check_olds(placed: &Placed<'_>, diagnostics: &mut Vec<Diagnostic>) {
    let func = &*placed.func;
    for contract in &func.contracts {
        let Olds::Misused(how) = &contract.olds else {
            continue;
        };
        let why = match how {
            Misused::InRequires => "is in a `requires`, which is checked on entry to the function: write the expression without `old(..)`".to_string(),
            Misused::NotOne => "takes one expression".to_string(),
            Misused::OfResult => {
                "refers to `result`, which does not exist before the call".to_string()
            }
            Misused::InAnother => {
                "is nested in another `old(..)`, which already denotes a value from before the call"
                    .to_string()
            }
            Misused::OfBound(name) => format!(
                "refers to `{name}`, which the contract itself binds: rename that binding"
            ),
            Misused::InMacro(name) => format!(
                "is inside `{name}!`, whose arguments rsfx cannot parse: move it out of the macro"
            ),
        };
        let clause = contract.kind.word();
        diagnostics.push(Diagnostic::new(
            RsfxCode::E0414,
            format!(
                "`old(..)` in the `{clause}` of function `{}` {why}",
                func.name.written()
            ),
            contract.span.line,
        ));
    }
}

/// A returned `&mut` reference keeps its borrow with the caller: a function whose body is wrapped
/// in a closure has no point at which to check the borrowed value before returning.
fn check_ensures(placed: &Placed<'_>, diagnostics: &mut Vec<Diagnostic>) {
    let func = &*placed.func;
    if !body_in_closure(placed, CoversIn::Counted) {
        return;
    }
    let checked = checked_after(func, CoversIn::Counted);
    let returns = func
        .return_type
        .as_deref()
        .and_then(|ty| syn::parse_str::<syn::Type>(ty).ok());
    let returns_mut_ref =
        matches!(returns, Some(syn::Type::Reference(reference)) if reference.mutability.is_some());
    // Outside of a trait, only an `old(..)` requires the closure.
    let mut needing_closure = checked
        .iter()
        .filter(|one| placed.of_trait || !one.before().is_empty());
    if let Some(contract) = needing_closure.next().filter(|_| returns_mut_ref) {
        let clause = contract.kind.word();
        let message = match placed.of_trait {
            true => format!(
                "`{}` returns a mutable reference from an `impl Trait for ..`, where its `{clause}` cannot be checked; move it to a method of an inherent `impl`, with the `{clause}` there",
                func.name.written()
            ),
            false => format!(
                "`{}` returns a mutable reference and destructures a parameter in its signature, so the `old(..)` of its `{clause}` cannot be checked; bind the parameter to a name",
                func.name.written()
            ),
        };
        diagnostics.push(Diagnostic::new(
            RsfxCode::E0113,
            message,
            contract.span.line,
        ));
    }
}

/// Warn ([`W0401`](crate::domain::code::RsfxCode::W0401)) on vacuous `requires` / `ensures` /
/// `covers` contracts across all functions and methods.
fn check_vacuous_contracts(placed: &Placed<'_>, diagnostics: &mut Vec<Diagnostic>) {
    if placed.is_contract || placed.nameless {
        return;
    }
    let func = &*placed.func;
    for contract in &func.contracts {
        let ContractSubstance::Vacuous(reason) = classify_contract(func, contract) else {
            continue;
        };
        let clause = contract.kind.word();
        let why = match reason {
            VacuousReason::AlwaysTrue => "it is always `true`",
            VacuousReason::AlwaysFalse => match contract.kind {
                ContractKind::Requires | ContractKind::Ensures => {
                    "it is always `false`, making the contract vacuously satisfied"
                }
                ContractKind::Covers => "it is always `false`, so no test case can satisfy it",
            },
            VacuousReason::Unbound => match contract.kind {
                ContractKind::Requires => "it does not reference any parameter or `self`",
                ContractKind::Ensures | ContractKind::Covers => {
                    "it does not reference any parameter, `self`, or `result`"
                }
            },
            VacuousReason::PassingVerdict => {
                "it only references `result`, which is `true` in every passing test case"
            }
        };
        diagnostics.push(Diagnostic::new(
            RsfxCode::W0401,
            format!(
                "vacuous `{clause}` contract on function `{}`: {why}",
                func.name.written()
            ),
            contract.span.line,
        ));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::parser::parse_program;

    /// The rules of the macro are read instead: a call left in the place of an item was already
    /// tried, up to a limit that the calls in it would all reach again.
    #[test]
    fn a_call_that_the_expansion_of_the_program_left_is_not_expanded_again() {
        const FAN: &str = "macro_rules! m { (stop) => { static T: u8 = std::process::id() as u8; }; \
                           ($($t:tt)*) => { m!($($t)* a); m!($($t)* b); }; }\n";
        for (call, expanded, code) in [
            ("m!();", 0, RsfxCode::E0101),
            ("impl S { m!(); }", 0, RsfxCode::E0101),
            // Among the arguments, a call was not tried.
            (
                "macro_rules! id { ($e:expr) => { $e }; }\nm!(id!(1));",
                1,
                RsfxCode::E0101,
            ),
            // In a body, it is expanded.
            ("fn f() with {} { m!(); }", 1, RsfxCode::E0101),
        ] {
            let program = parse_program(&format!("{FAN}struct S;\n{call}\n")).unwrap();
            let configured = Configured::of(&program, None);
            let symbols = Symbols::of(&configured);
            let found = check_with(&configured, &symbols);
            assert!(
                found.iter().any(|one| one.code == code),
                "{call}: {found:?}"
            );
            assert_eq!(symbols.expanded_in_bodies(), expanded, "{call}");
        }
    }

    #[test]
    fn allows_hello_world_with_console_effect() {
        let src = r#"
fn greet(name: &str) -> String with {} {
    format!("Hello, {}!", name)
}

fn main() with { Console } {
    let msg = greet("World");
    println!("{}", msg);
}
"#;
        let program = parse_program(src).unwrap();
        let diags = check_effects(&program);
        assert!(diags.is_empty(), "unexpected diagnostics: {diags:?}");
    }

    #[test]
    fn rejects_console_io_in_pure_function() {
        let src = r#"
fn pure_fn() with {} {
    println!("nope");
}
"#;
        let program = parse_program(src).unwrap();
        let diags = check_effects(&program);
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].code, RsfxCode::E0101);
    }

    #[test]
    fn rejects_io_effect_mixed_with_stm() {
        let src = r#"
fn bad_tx() with { STM, Console } {
    println!("io inside stm");
}
"#;
        let program = parse_program(src).unwrap();
        let diags = check_effects(&program);
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].code, RsfxCode::E0102);
    }

    #[test]
    fn allows_trait_effect_and_using_discharge() {
        let src = r#"
#[effect]
trait Clock {
    fn now(&self) -> u64;
}

fn stamp() -> u64 with { Clock } {
    Clock::now()
}

fn main() with { Console } {
    using Clock = FakeClock { fixed: 42 };
    println!("{}", stamp());
}
"#;
        let program = parse_program(src).unwrap();
        let diags = check_effects(&program);
        assert!(diags.is_empty(), "unexpected diagnostics: {diags:?}");
    }

    #[test]
    fn rejects_unhandled_trait_effect_call() {
        let src = r#"
#[effect]
trait Clock {
    fn now(&self) -> u64;
}

fn stamp() -> u64 with { Clock } {
    Clock::now()
}

fn pure_caller() -> u64 with {} {
    stamp()
}
"#;
        let program = parse_program(src).unwrap();
        let diags = check_effects(&program);
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].code, RsfxCode::E0101);
    }

    #[test]
    fn rejects_dropped_linear_resource() {
        let src = r#"
#[linear]
struct TxToken {
    id: u64,
}

#[effect]
trait Tx {
    fn begin(&self) -> TxToken;
    fn commit(&self, tok: TxToken);
}

fn leaky() with { Tx } {
    let tok = Tx::begin();
}
"#;
        let program = parse_program(src).unwrap();
        let diags = check_effects(&program);
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].code, RsfxCode::E0201);
    }

    #[test]
    fn enforces_exact_graded_effect_count() {
        let src = r#"
#[effect]
trait Audit {
    fn record(&self, msg: &str);
}

fn ok_once() with { Audit[1] } {
    Audit::record("done");
}

fn bad_twice() with { Audit[1] } {
    Audit::record("one");
    Audit::record("two");
}
"#;
        let program = parse_program(src).unwrap();
        let diags = check_effects(&program);
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].code, RsfxCode::E0301);
    }

    #[test]
    fn enforces_indexed_effect_state_transitions() {
        let src = r#"
#[effect]
trait Conn {
    #[transition(Disconnected -> Connected)]
    fn connect(&self);
    #[transition(Connected -> Authenticated)]
    fn auth(&self);
}

fn ok_login() with { Conn(Disconnected -> Authenticated) } {
    Conn::connect();
    Conn::auth();
}

fn bad_order() with { Conn(Disconnected -> Authenticated) } {
    Conn::auth();
    Conn::connect();
}
"#;
        let program = parse_program(src).unwrap();
        let diags = check_effects(&program);
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].code, RsfxCode::E0302);
    }

    #[test]
    fn enforces_effect_alias_domain_boundary_and_generic_linear() {
        let src = r#"
#[linear]
struct TxScope<Ctx> {
    id: u64,
}

#[effect]
trait OrderTx {
    #[transition(Open -> Committed)]
    fn commit(&self, tx: TxScope<OrderCtx>) -> u64;
}

#[effect]
trait Audit {
    fn record(&self, msg: &str);
}

#[effect]
trait BillingRepo {
    fn charge(&self);
}

type OrderWrite = { OrderTx(Open -> Committed), Audit[1] };

fn ok_place(tx: TxScope<OrderCtx>) -> u64 with OrderWrite {
    let id = OrderTx::commit(tx);
    Audit::record("placed");
    id
}

fn bad_cross_context(tx: TxScope<OrderCtx>) -> u64 with OrderWrite {
    BillingRepo::charge();
    let id = OrderTx::commit(tx);
    Audit::record("placed");
    id
}
"#;
        let program = parse_program(src).unwrap();
        let diags = check_effects(&program);
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].code, RsfxCode::E0101);
    }

    #[test]
    fn rejects_unknown_effect_alias() {
        let src = r#"
fn orphan() with NoSuchPolicy {}
"#;
        let program = parse_program(src).unwrap();
        let diags = check_effects(&program);
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].code, RsfxCode::E0103);
    }

    #[test]
    fn rejects_linear_consumed_only_in_one_branch() {
        let src = r#"
#[linear]
struct TxToken { id: u64 }

#[effect]
trait Tx {
    fn begin(&self) -> TxToken;
    fn commit(&self, tok: TxToken);
}

fn partial(flag: bool) with { Tx } {
    let tok = Tx::begin();
    if flag {
        Tx::commit(tok);
    }
}
"#;
        let program = parse_program(src).unwrap();
        let diags = check_effects(&program);
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].code, RsfxCode::E0201);
    }

    #[test]
    fn allows_linear_consumed_in_both_branches() {
        let src = r#"
#[linear]
struct TxToken { id: u64 }

#[effect]
trait Tx {
    fn begin(&self) -> TxToken;
    fn commit(&self, tok: TxToken);
    fn rollback(&self, tok: TxToken);
}

fn complete(flag: bool) with { Tx } {
    let tok = Tx::begin();
    if flag {
        Tx::commit(tok);
    } else {
        Tx::rollback(tok);
    }
}
"#;
        let program = parse_program(src).unwrap();
        let diags = check_effects(&program);
        assert!(diags.is_empty(), "unexpected diagnostics: {diags:?}");
    }

    #[test]
    fn rejects_divergent_state_transition_branches() {
        let src = r#"
#[effect]
trait Conn {
    #[transition(Disconnected -> Connected)]
    fn connect(&self);
    #[transition(Connected -> Authenticated)]
    fn auth(&self);
}

fn flaky(flag: bool) with { Conn(Disconnected -> Authenticated) } {
    Conn::connect();
    if flag {
        Conn::auth();
    }
}
"#;
        let program = parse_program(src).unwrap();
        let diags = check_effects(&program);
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].code, RsfxCode::E0302);
    }

    #[test]
    fn rejects_mut_effect_called_from_immutable_context() {
        let src = r#"
#[effect]
trait Store {
    fn append(&mut self, item: u64);
}

fn read_only() with { Store } {
    Store::append(1);
}
"#;
        let program = parse_program(src).unwrap();
        let diags = check_effects(&program);
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].code, RsfxCode::E0104);
    }

    #[test]
    fn rejects_linear_value_leaked_on_question_mark_early_return() {
        let src = r#"
#[linear]
struct Permit { id: u64 }

#[effect]
trait Store {
    fn acquire(&self) -> Permit;
    fn commit(&mut self, p: Permit);
}

fn risky() -> Result<(), String> with { mut Store } {
    let p = Store::acquire();
    let _x = may_fail()?;
    Store::commit(p);
    Ok(())
}
"#;
        let program = parse_program(src).unwrap();
        let diags = check_effects(&program);
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].code, RsfxCode::E0201);
    }

    /// `f` with this body, where `Gate::pass` returns a linear `Pass` in a `Result`.
    fn check_gate_body(body: &str) -> Vec<Diagnostic> {
        let src = format!(
            r#"
#[derive(Debug)]
#[linear]
pub(crate) struct Pass {{ h: u64 }}
#[effect]
trait Gate {{ fn pass(&mut self, h: u64) -> Result<Pass, String>; }}
fn spend(p: Pass) -> u64 {{ let Pass {{ h }} = p; h }}
fn other() -> Result<u64, String> {{ Ok(1) }}
fn f(k: bool) -> Result<u64, String>
    with {{ mut Gate }}
{{
{body}
}}
"#
        );
        check_effects(&parse_program(&src).unwrap())
    }

    #[test]
    fn rejects_linear_value_dropped_after_it_was_unwrapped_from_a_result() {
        let diags = check_gate_body("    let green = Gate::pass(1)?;\n    Ok(1)");
        assert_eq!(diags.len(), 1, "{diags:?}");
        assert_eq!(
            (diags[0].code.to_string().as_str(), diags[0].line),
            ("E0201", 12)
        );
    }

    #[test]
    fn rejects_unwrapped_linear_value_leaked_on_early_return() {
        let call = "    let green = Gate::pass(1)\n        .map_err(|e| e)?;\n";
        let on_question = check_gate_body(&format!("{call}    other()?;\n    Ok(spend(green))"));
        assert_eq!(on_question.len(), 1, "{on_question:?}");
        assert!(on_question[0].message.contains("early return"));
        let in_branch = check_gate_body(&format!(
            "{call}    if k {{\n        return Ok(0);\n    }}\n    Ok(spend(green))"
        ));
        assert_eq!(in_branch.len(), 1, "{in_branch:?}");
        assert!(in_branch[0].message.contains("early return"));
    }

    #[test]
    fn rejects_linear_value_discarded_by_a_statement_or_underscore() {
        let diags = check_gate_body("    Gate::pass(1)?;\n    let _ = Gate::pass(2);\n    Ok(1)");
        assert_eq!(diags.len(), 2, "{diags:?}");
        assert!(diags.iter().all(|d| d.message.contains("discarded")));
    }

    #[test]
    fn allows_linear_value_unwrapped_and_consumed() {
        let diags = check_gate_body(
            "    let green = Gate::pass(1).map_err(|e| e)?;\n    let n = spend(green);\n    let Ok(two) = Gate::pass(2) else {\n        return Ok(0);\n    };\n    Ok(n + spend(two))",
        );
        assert!(diags.is_empty(), "{diags:?}");
    }

    #[test]
    fn rejects_linear_struct_that_derives_clone() {
        let program = parse_program("#[linear]\n#[derive(Clone)]\nstruct Pass;\n").unwrap();
        let diags = check_effects(&program);
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].code, RsfxCode::E0202);
    }

    #[test]
    fn checks_effects_of_attributed_and_restricted_methods() {
        let src = r#"
struct Branch;
impl Branch {
    #[must_use]
    pub(crate) fn name(&self) -> u64 with {} {
        println!("io");
        1
    }
}
"#;
        let diags = check_effects(&parse_program(src).unwrap());
        assert_eq!(diags.len(), 1, "{diags:?}");
        assert_eq!(
            (diags[0].code.to_string().as_str(), diags[0].line),
            ("E0101", 6)
        );
    }

    #[test]
    fn reads_bodies_with_non_ascii_text() {
        let src = r#"
#[linear]
struct Pass { h: u64 }
fn spend(p: Pass) -> u64 { let Pass { h } = p; h }
fn f(p: Pass, k: bool) -> u64 {
    /* branch枝 */
    let s = "枝";
    if k { spend(p) } else { 0 }
}
"#;
        let diags = check_effects(&parse_program(src).unwrap());
        assert_eq!(diags.len(), 1, "{diags:?}");
        assert!(diags[0].message.contains("not consumed on all branches"));
    }

    #[test]
    fn rejects_blocking_effect_inside_async_function() {
        let src = r#"
async fn bad_worker() with { Async, Blocking } {
    std::thread::sleep(std::time::Duration::from_millis(1));
}
"#;
        let diags = check_effects(&parse_program(src).unwrap());
        assert_eq!(diags.len(), 1, "{diags:?}");
        assert_eq!(diags[0].code, RsfxCode::E0204);
    }

    #[test]
    fn rejects_linear_value_held_across_await() {
        let src = r#"
#[linear]
struct LockGuard { id: u64 }

fn acquire() -> LockGuard { LockGuard { id: 1 } }
fn release(g: LockGuard) { let LockGuard { id: _ } = g; }
async fn yield_now() {}

async fn bad_lock_across_await() with { Async } {
    let guard = acquire();
    yield_now().await;
    release(guard);
}
"#;
        let diags = check_effects(&parse_program(src).unwrap());
        assert_eq!(diags.len(), 1, "{diags:?}");
        assert_eq!(diags[0].code, RsfxCode::E0203);
        assert!(diags[0].message.contains("guard"));
    }

    #[test]
    fn allows_linear_consumed_before_or_by_await() {
        let src = r#"
#[linear]
struct LockGuard { id: u64 }
#[linear]
struct JoinHandle { id: u64 }

fn acquire() -> LockGuard { LockGuard { id: 1 } }
fn release(g: LockGuard) { let LockGuard { id: _ } = g; }
fn spawn_task() -> JoinHandle { JoinHandle { id: 7 } }
async fn join_task(h: JoinHandle) -> u64 { let JoinHandle { id } = h; id }

async fn good_structured() -> u64 with { Async } {
    let guard = acquire();
    release(guard);
    let handle = spawn_task();
    join_task(handle).await
}
"#;
        let diags = check_effects(&parse_program(src).unwrap());
        assert!(diags.is_empty(), "unexpected diagnostics: {diags:?}");
    }

    #[test]
    fn rejects_dropped_linear_join_handle() {
        let src = r#"
#[linear]
struct JoinHandle { id: u64 }

fn spawn_task() -> JoinHandle { JoinHandle { id: 7 } }

async fn leaky_spawn() with { Async } {
    let _handle = spawn_task();
}
"#;
        let diags = check_effects(&parse_program(src).unwrap());
        assert_eq!(diags.len(), 1, "{diags:?}");
        assert_eq!(diags[0].code, RsfxCode::E0201);
    }
}
