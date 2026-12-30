use std::cell::LazyCell;
use std::collections::{BTreeMap, BTreeSet};

use quote::{ToTokens, format_ident, quote};
use syn::visit_mut::VisitMut;

use crate::domain::ast::{
    About, ContractKind, Diagnostic, Effect, EffectSet, EffectTraitDecl, Item, Mark, Misused,
    MockOf, Olds, Program, StateTransition, StructDecl, UnresolvedEffect,
};
use crate::domain::code::RsfxCode;
use crate::domain::contract_check::{ContractSubstance, VacuousReason, classify_contract};
use crate::domain::deps::check_deps;
use crate::domain::flow::analyze;
use crate::domain::ghost::check_ghosts;
use crate::domain::lower::{CoversIn, body_in_closure, checked_after};
use crate::domain::macros::expanded;
use crate::domain::module_contract::{check_handed_ports, check_module_contracts, effect_ceilings};
use crate::domain::no_alloc::check_no_alloc;
use crate::domain::no_swallow::check_no_swallow;
use crate::domain::no_wildcard_match::check_no_wildcard_match;
use crate::domain::seal_fields::check_seal_fields;
use crate::domain::symbols::{Home, Open, Placed, Symbols, Ty, names_of, submodule};
use crate::domain::trait_impls::{StdTrait, TraitImpl, derived, impls_for_linear};

/// Verify effect containment, STM isolation, linear resource consumption (1-to-1), that a
/// `#[linear(ghost)]` holds nothing at run time ([`ghost`](crate::domain::ghost)),
/// graded effect counts (`Effect[n]`), indexed effect state transitions (`Effect(A -> B)`),
/// the static contract attributes ([`no_alloc`](crate::domain::no_alloc),
/// [`no_swallow`](crate::domain::no_swallow),
/// [`no_wildcard_match`](crate::domain::no_wildcard_match)),
/// and vacuous contract warnings ([`W0401`](crate::domain::code::RsfxCode::W0401):
/// `requires`/`ensures`/`covers` that are always `true`,
/// `requires false` and `covers false`, those that reference no parameter, `self`, `const` generic,
/// or `result`, and a `covers` that references only the verdict of a `#[property]`).
///
/// Where [`effects_declared_twice`] reports anything, that is all that is said.
pub fn check_effects(program: &Program) -> Vec<Diagnostic> {
    // What would be said of effects that are mixed up is not to be trusted.
    let twice = effects_declared_twice(program);
    if !twice.is_empty() {
        return twice;
    }
    check_with(program, &Symbols::of(program))
}

/// The same of a program that declares no effect twice.
pub fn check_with(program: &Program, symbols: &Symbols) -> Vec<Diagnostic> {
    let mut diagnostics = Vec::new();
    let impls = impls_for_linear(program, symbols);
    check_linear_not_copied(program, symbols, &impls, &mut diagnostics);
    check_ghosts(program, symbols, &impls, &mut diagnostics);
    check_declared_names(program, None, &mut diagnostics);
    check_mocks(program, None, symbols, &mut diagnostics);
    check_module_contracts(program, symbols, &mut diagnostics);
    check_deps(program, symbols, &mut diagnostics);
    check_no_alloc(program, symbols, &mut diagnostics);
    check_no_swallow(program, symbols, &mut diagnostics);
    check_no_wildcard_match(program, symbols, &mut diagnostics);
    check_seal_fields(program, symbols, &mut diagnostics);
    check_port_structs(program, None, symbols, &mut diagnostics);
    // What a macro of the program makes is looked at as what is written where its call stands.
    let made = expanded(program);
    let (all_code, unreadable) = symbols.code_of(&made.program);
    diagnostics.extend(unreadable);

    let ceilings = effect_ceilings(&made.program);
    for placed in all_code {
        let func = &*placed.func;
        let file = symbols.file_of(&placed.module);
        let from = diagnostics.len();
        // A name of its `with` that is refused (`with UnknownPolicy`, `with { Alias[1] }`).
        for UnresolvedEffect { name, why } in &func.unresolved {
            if let Some(why) = why.said(name) {
                let message = format!(
                    "function `{}` names `{name}` in its `with`, {why}",
                    func.name
                );
                diagnostics.push(Diagnostic::new(RsfxCode::E0103, message, func.span.line));
            }
        }

        check_handler(&placed, symbols, &mut diagnostics);
        check_olds(&placed, &mut diagnostics);
        check_ensures(&placed, &mut diagnostics);
        check_vacuous_contracts(&placed, &mut diagnostics);
        check_handed_ports(&placed, symbols, &ceilings, &mut diagnostics);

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
                        func.name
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
                    func.name
                ),
                func.span.line,
            ));
        }

        match analyze(&placed, symbols) {
            Ok(analysis) => {
                // What a `with` that is not known would give, or give as `mut`, is not known, too.
                let known = func.unresolved.is_empty();
                diagnostics.extend(analysis.diagnostics.into_iter().filter(|said| {
                    known || (said.code != RsfxCode::E0101 && said.code != RsfxCode::E0104)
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
        for said in &mut diagnostics[from..] {
            said.file = file.map(str::to_string);
            if let Some(name) = &placed.made_by {
                said.message
                    .push_str(&format!(" (in what `{name}!` makes)"));
            }
            if placed.is_contract && said.code == RsfxCode::E0101 {
                said.message.push_str(
                    "; a contract speaks of the arguments and of `result`, and uses no effect",
                );
            }
        }
    }

    diagnostics
}

/// Two `#[effect]` declarations that have one name and are not the same
/// ([`E0114`](crate::domain::code::RsfxCode::E0114)): each is said at
/// the later one, with the place of the first. `Fs` and `FS`, the names of one built-in effect,
/// count as one name ([`Effect::parse`] reads them as that one): a `with` and a `using` take
/// either of them for an effect that is declared by the other, so that with two such effects it is
/// not settled which is meant.
///
/// An effect is known by its name alone, so what is known of one of the two would be said of the
/// other. They are not the same where they are in modules of two paths, are written with two names
/// (`Fs` and `FS`), or say something else of the effect: its operations, but for their bodies, its
/// supertraits, or the generics and fields of an `#[effect] struct`. Two that are the same in all
/// of this, as where a `#[cfg(..)]` chooses one of them, are one. To mend it, give one effect a
/// name of its own, keep one of the declarations, or write both the same where a `#[cfg(..)]`
/// chooses one.
pub fn effects_declared_twice(program: &Program) -> Vec<Diagnostic> {
    // Only for the types of two operations of one name, which few programs have.
    let symbols = LazyCell::new(|| Symbols::of(program));
    let mut all = Vec::new();
    declared_effects(program, "", None, &mut all);
    let mut firsts: BTreeMap<Effect, &DeclaredEffect<'_>> = BTreeMap::new();
    let mut diagnostics = Vec::new();
    for later in &all {
        let first = *firsts.entry(Effect::parse(later.name)).or_insert(later);
        let (name, first_name) = (later.name, first.name);
        let module = module_said(&first.module);
        let place = first.place();
        let message = if name != first_name {
            format!(
                "effect `{name}` has the name of the same built-in effect as `{first_name}`, which is declared in {module} ({place}): keep one of them"
            )
        } else if later.module != first.module {
            format!(
                "effect `{name}` is declared in {module}, too ({place}): rsfx knows an effect by its name alone, so give one of them another"
            )
        } else if later.known != first.known
            || !later
                .known
                .gives_types_of(&first.known, |ty| symbols.settle(ty.clone(), &first.module))
        {
            format!(
                "effect `{name}` is declared in {module} more than once, and not the same each time ({place}): keep one of them, or write both the same where a `#[cfg(..)]` chooses one"
            )
        } else {
            continue;
        };
        let said = Diagnostic::new(RsfxCode::E0114, message, later.line);
        diagnostics.push(said.in_file(later.file));
    }
    diagnostics
}

/// One `#[effect]` declaration, and where it is.
struct DeclaredEffect<'a> {
    name: &'a str,
    module: String,
    file: Option<&'a str>,
    line: usize,
    known: KnownEffect<'a>,
}

impl DeclaredEffect<'_> {
    fn place(&self) -> String {
        match self.file {
            Some(file) => format!("{file}:{}", self.line),
            None => format!("line {}", self.line),
        }
    }
}

/// What rsfx knows of an effect from one declaration of it. What cannot be read, which rustc says,
/// is compared by its text.
#[derive(PartialEq)]
enum KnownEffect<'a> {
    Trait {
        ops: BTreeMap<&'a str, KnownOp<'a>>,
        supers: Result<BTreeSet<Vec<String>>, &'a str>,
    },
    Struct(Result<KnownPorts, &'a str>),
}

#[derive(PartialEq)]
struct KnownOp<'a> {
    takes_mut: bool,
    returns: Option<Result<Ty, &'a str>>,
    transition: Option<&'a StateTransition>,
    given: &'a EffectSet,
    unresolved: &'a [UnresolvedEffect],
}

#[derive(PartialEq)]
struct KnownPorts {
    /// The bounds of a type parameter say what port a field of it is.
    generics: String,
    /// The name and the type of each field.
    fields: Vec<(Option<String>, String)>,
}

impl<'a> KnownEffect<'a> {
    fn of_trait(decl: &'a EffectTraitDecl) -> Self {
        let ops = decl.methods.iter().map(|method| {
            let returns = method.return_type.as_deref();
            let op = KnownOp {
                takes_mut: method.takes_mut,
                returns: returns.map(|text| Ty::parse_full(text).ok_or(text)),
                transition: method.transition.as_ref(),
                given: &method.effects,
                unresolved: &method.unresolved,
            };
            (method.name.as_str(), op)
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

    /// Whether the operations, which are equal, give types that the program declares at the same
    /// places: two [`Ty`] of one name are equal wherever they are from. `settle` follows the names
    /// in a type.
    fn gives_types_of(&self, other: &Self, settle: impl Fn(&Ty) -> Ty) -> bool {
        let (Self::Trait { ops, .. }, Self::Trait { ops: others, .. }) = (self, other) else {
            return true;
        };
        ops.values()
            .zip(others.values())
            .all(|(op, other)| match (&op.returns, &other.returns) {
                (Some(Ok(ty)), Some(Ok(other))) => {
                    are_of_the_same_places(&settle(ty), &settle(other))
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
            let name = field.ident.as_ref().map(ToString::to_string);
            (name, field.ty.to_token_stream().to_string())
        });
        Self::Struct(Ok(KnownPorts {
            generics: quote!(#generics #bounds).to_string(),
            fields: fields.collect(),
        }))
    }
}

/// Whether two settled types, and those in them, are declared at the same places of the program.
/// One that is not declared in it (`io::Result`, `std::io::Result`) is known by its name alone.
fn are_of_the_same_places(one: &Ty, other: &Ty) -> bool {
    fn place(ty: &Ty) -> Option<&Home> {
        Some(&ty.home).filter(|home| matches!(home, Home::Own { .. }))
    }
    place(one) == place(other)
        && one.args.len() == other.args.len()
        && one
            .args
            .iter()
            .zip(&other.args)
            .all(|(one, other)| are_of_the_same_places(one, other))
}

/// Names each lifetime of a struct by its number, in the order they are declared: `App<'a>` and
/// `App<'b>` say the same.
#[derive(Default)]
struct NumberLifetimes(Vec<syn::Ident>);

impl VisitMut for NumberLifetimes {
    fn visit_lifetime_mut(&mut self, lifetime: &mut syn::Lifetime) {
        let name = &lifetime.ident;
        if name == "static" || name == "_" {
            return;
        }
        // The generics are visited before the fields, so the first use is the declaration.
        let known = self.0.iter().position(|one| one == name);
        let number = known.unwrap_or(self.0.len());
        if known.is_none() {
            self.0.push(name.clone());
        }
        lifetime.ident = format_ident!("l{}", number);
    }
}

/// The `#[effect]` declarations of a program, in the order they are written.
fn declared_effects<'a>(
    program: &'a Program,
    module: &str,
    within: Option<&'a str>,
    all: &mut Vec<DeclaredEffect<'a>>,
) {
    let file = program.file.as_deref().or(within);
    for item in &program.items {
        let (name, span, known) = match item {
            Item::EffectTrait(decl) => (&decl.name, decl.span, KnownEffect::of_trait(decl)),
            Item::EffectStruct(decl) => (&decl.name, decl.span, KnownEffect::of_struct(decl)),
            Item::ModInline { name, program, .. } => {
                declared_effects(program, &submodule(module, name), file, all);
                continue;
            }
            _ => continue,
        };
        all.push(DeclaredEffect {
            name,
            module: module.to_string(),
            file,
            line: span.line,
            known,
        });
    }
}

/// A module as a message names it.
fn module_said(module: &str) -> String {
    if module.is_empty() {
        "the root of the program".to_string()
    } else {
        format!("`{module}`")
    }
}

/// Whoever calls a method of a trait sees the `with` of the trait alone: a handler has the same,
/// and a method of any other trait has none.
fn check_handler(placed: &Placed<'_>, symbols: &Symbols, diagnostics: &mut Vec<Diagnostic>) {
    let func = &*placed.func;
    if !placed.of_trait || placed.nameless {
        return;
    }
    let message = match &placed.handles {
        None if func.effects.is_empty() => return,
        None => format!(
            "method `{}` has a `with`, but its trait is no `#[effect] trait`: its callers would not know",
            func.name
        ),
        Some(effect) => {
            let Some(op) = symbols.op(effect, &func.name) else {
                return;
            };
            // What either `with` holds may not be all known.
            if !func.unresolved.is_empty() || !op.given_is_whole || op.given == func.effects {
                return;
            }
            let open = symbols.open_effects(func, &placed.module);
            format!(
                "method `{}` has `with {{ {} }}`, but `{effect}` declares it with `{{ {} }}`",
                func.name,
                say(&func.effects, symbols, &open),
                say(&op.given, symbols, &Open::new())
            )
        }
    };
    diagnostics.push(Diagnostic::new(RsfxCode::E0109, message, func.span.line));
}

fn say(effects: &EffectSet, symbols: &Symbols, open: &Open) -> String {
    let specs = effects.specs().map(|spec| {
        let mut front = String::new();
        let mut behind = String::new();
        if let Some(marks) = spec.marks() {
            for mark in marks.iter() {
                match mark {
                    Mark::Mut => front = format!("{mark} "),
                    Mark::Grade(_) | Mark::Step(_) => behind.push_str(&mark.to_string()),
                }
            }
        }
        format!("{front}{}{behind}", symbols.shown(&spec.effect, open))
    });
    specs.collect::<Vec<_>>().join(", ")
}

/// A mock is for effects there are.
fn check_mocks(
    program: &Program,
    within: Option<&str>,
    symbols: &Symbols,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let file = program.file.as_deref().or(within);
    for mock in &program.mocks {
        let mut about = About::Code;
        let said: Vec<String> = match &mock.of {
            MockOf::Nothing => vec![format!(
                "`{}` is marked as a mock of nothing: write `#[mock(Effect)]`",
                mock.ty
            )],
            MockOf::Effects(names) => {
                about = About::Name;
                let unknown = names
                    .iter()
                    .filter(|name| !symbols.effects.contains_key(*name));
                unknown
                    .map(|name| {
                        format!(
                            "`{}` is marked as a mock of `{name}`, which is no `#[effect] trait`",
                            mock.ty
                        )
                    })
                    .collect()
            }
            MockOf::Malformed(why) => vec![format!(
                "`#[mock(..)]` on `{}` cannot be read ({why}): write `#[mock(Effect)]`, or `#[mock(One, Two)]`",
                mock.ty
            )],
        };
        let said = said.into_iter().map(|said| {
            Diagnostic::new(RsfxCode::E0103, said, mock.span.line)
                .in_file(file)
                .about(about)
        });
        diagnostics.extend(said);
    }
    for item in &program.items {
        if let Item::ModInline { program, .. } = item {
            check_mocks(program, file, symbols, diagnostics);
        }
    }
}

/// The `with` of an operation, and an effect alias, name only what there is.
fn check_declared_names(
    program: &Program,
    within: Option<&str>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let file = program.file.as_deref().or(within);
    for item in &program.items {
        match item {
            Item::EffectTrait(decl) => {
                for method in &decl.methods {
                    for UnresolvedEffect { name, why } in &method.unresolved {
                        if let Some(why) = why.said(name) {
                            let message = format!(
                                "operation `{}::{}` names `{name}` in its `with`, {why}",
                                decl.name, method.name
                            );
                            let said = Diagnostic::new(RsfxCode::E0103, message, method.span.line);
                            diagnostics.push(said.in_file(file));
                        }
                    }
                }
            }
            Item::EffectAlias(decl) => {
                for UnresolvedEffect { name, why } in &decl.unresolved {
                    if let Some(why) = why.said(name) {
                        let message = format!("effect alias `{}` names `{name}`, {why}", decl.name);
                        let said = Diagnostic::new(RsfxCode::E0103, message, decl.span.line);
                        diagnostics.push(said.in_file(file));
                    }
                }
            }
            Item::ModInline { program, .. } => check_declared_names(program, file, diagnostics),
            _ => {}
        }
    }
}

/// An `#[effect] struct` is one for the ports in it.
fn check_port_structs(
    program: &Program,
    within: Option<&str>,
    symbols: &Symbols,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let file = program.file.as_deref().or(within);
    for item in &program.items {
        match item {
            Item::EffectStruct(decl)
                if symbols
                    .held_in(&Effect::Custom(decl.name.clone()))
                    .is_empty() =>
            {
                let message = format!(
                    "`#[effect] struct {}` holds no port: none of its fields names an `#[effect] trait`",
                    decl.name
                );
                let said = Diagnostic::new(RsfxCode::E0112, message, decl.span.line);
                diagnostics.push(said.in_file(file));
            }
            Item::ModInline { program, .. } => {
                check_port_structs(program, file, symbols, diagnostics);
            }
            _ => {}
        }
    }
}

/// A `#[linear]` struct that has `Clone` or `Copy`, by `derive` or by an `impl` in `impls`,
/// could be spent more than once.
fn check_linear_not_copied(
    program: &Program,
    symbols: &Symbols,
    impls: &[TraitImpl],
    diagnostics: &mut Vec<Diagnostic>,
) {
    check_linear_not_derived(program, "", None, symbols, diagnostics);
    for one in impls.iter().filter(|one| one.of.makes_a_second()) {
        let message = format!(
            "linear struct `{}` must not implement `{}`: its value could be used more than once",
            one.name,
            one.of.name()
        );
        let said = Diagnostic::new(RsfxCode::E0202, message, one.line);
        diagnostics.push(said.in_file(one.file.as_deref()));
    }
}

/// The same of the `derive`s, for the linear structs of a module and of those inside of it.
fn check_linear_not_derived(
    program: &Program,
    module: &str,
    within: Option<&str>,
    symbols: &Symbols,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let file = program.file.as_deref().or(within);
    for item in &program.items {
        match item {
            Item::LinearStruct(decl, _) => {
                // One that cannot be read is said by rustc.
                let read = syn::parse_str::<syn::ItemStruct>(&decl.raw_struct);
                let has_derive = read.is_ok_and(|read| {
                    let mut attrs = read.attrs.iter();
                    attrs.any(|attr| derives_copy(&attr.meta, module, symbols))
                });
                if has_derive {
                    let said = Diagnostic::new(
                        RsfxCode::E0202,
                        format!(
                            "linear struct `{}` must not derive `Clone` or `Copy`",
                            decl.name
                        ),
                        decl.span.line,
                    );
                    diagnostics.push(said.in_file(file));
                }
            }
            Item::ModInline { name, program, .. } => {
                let module = submodule(module, name);
                check_linear_not_derived(program, &module, file, symbols, diagnostics);
            }
            _ => {}
        }
    }
}

/// An `old(..)` that stands for no value from before the call ([`old`](crate::domain::old)).
fn check_olds(placed: &Placed<'_>, diagnostics: &mut Vec<Diagnostic>) {
    let func = &*placed.func;
    for contract in &func.contracts {
        let Olds::Misused(how) = &contract.olds else {
            continue;
        };
        let why = match how {
            Misused::InRequires => "stands in a `requires`, which is looked at when the function is entered: write what is in it".to_string(),
            Misused::NotOne => "takes one expression".to_string(),
            Misused::OfResult => {
                "speaks of `result`, which is not there before the call".to_string()
            }
            Misused::InAnother => {
                "stands in another one, which is from before the call already".to_string()
            }
            Misused::OfBound(name) => format!(
                "speaks of `{name}`, which the contract itself binds: give it another name there"
            ),
            Misused::InMacro(name) => format!(
                "stands in `{name}!`, whose arguments rsfx cannot read: take it out of the macro"
            ),
        };
        let clause = contract.kind.word();
        diagnostics.push(Diagnostic::new(
            RsfxCode::E0414,
            format!(
                "`old(..)` in the `{clause}` of function `{}` {why}",
                func.name
            ),
            contract.span.line,
        ));
    }
}

/// What is lent to be changed is with who asked for it: a function whose body is a closure in it
/// has no place to look at it on the way.
fn check_ensures(placed: &Placed<'_>, diagnostics: &mut Vec<Diagnostic>) {
    let func = &*placed.func;
    if !body_in_closure(placed, CoversIn::Counted) {
        return;
    }
    let looked_at = checked_after(func, CoversIn::Counted);
    let returns = func
        .return_type
        .as_deref()
        .and_then(|ty| syn::parse_str::<syn::Type>(ty).ok());
    let lends = matches!(returns, Some(syn::Type::Reference(lent)) if lent.mutability.is_some());
    // Outside of a trait it is the `old(..)` that asks for the closure.
    let mut asks = looked_at
        .iter()
        .filter(|one| placed.of_trait || !one.before().is_empty());
    if let Some(contract) = asks.next().filter(|_| lends) {
        let clause = contract.kind.word();
        let message = match placed.of_trait {
            true => format!(
                "`{}` lends something to be changed from an `impl Trait for ..`, where its `{clause}` cannot be held to; let a method of the type's own `impl` do it, with the `{clause}` there",
                func.name
            ),
            false => format!(
                "`{}` lends something to be changed and takes an argument apart in its head, where the `old(..)` of its `{clause}` cannot be held to; let it take the argument by a name",
                func.name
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
                ContractKind::Covers => "it is always `false`, so no case can meet it",
            },
            VacuousReason::Unbound => match contract.kind {
                ContractKind::Requires => "it does not reference any parameter or `self`",
                ContractKind::Ensures | ContractKind::Covers => {
                    "it does not reference any parameter, `self`, or `result`"
                }
            },
            VacuousReason::PassingVerdict => {
                "it only references `result`, which says `true` in each case that passes"
            }
        };
        diagnostics.push(Diagnostic::new(
            RsfxCode::W0401,
            format!(
                "vacuous `{clause}` contract on function `{}`: {why}",
                func.name
            ),
            contract.span.line,
        ));
    }
}

/// Whether an attribute derives `Clone` or `Copy`, by itself or under a `cfg_attr`.
fn derives_copy(attr: &syn::Meta, module: &str, symbols: &Symbols) -> bool {
    type Metas = syn::punctuated::Punctuated<syn::Meta, syn::Token![,]>;
    let syn::Meta::List(list) = attr else {
        return false;
    };
    let Ok(given) = list.parse_args_with(Metas::parse_terminated) else {
        return false;
    };
    if list.path.is_ident("derive") {
        given.iter().any(|one| {
            let of = derived(one.path(), module, symbols);
            of.is_some_and(StdTrait::makes_a_second)
        })
    } else {
        // The first of a `cfg_attr` is its condition.
        let mut given = given.iter().skip(1);
        list.path.is_ident("cfg_attr") && given.any(|one| derives_copy(one, module, symbols))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::parser::parse_program;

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

    /// `f` with this body, where `Gate::pass` gives a linear `Pass` in a `Result`.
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
    fn allows_linear_value_unwrapped_and_spent() {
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
