use crate::domain::ast::{
    ContractKind, Diagnostic, Effect, EffectGrade, EffectSet, Item, Program, UnresolvedEffect,
};
use crate::domain::contract_check::{ContractSubstance, VacuousReason, classify_contract};
use crate::domain::flow::analyze;
use crate::domain::ghost::check_ghosts;
use crate::domain::lower::{CoversIn, checked_after};
use crate::domain::module_contract::{check_handed_ports, check_module_contracts, effect_ceilings};
use crate::domain::no_alloc::check_no_alloc;
use crate::domain::no_swallow::check_no_swallow;
use crate::domain::no_wildcard_match::check_no_wildcard_match;
use crate::domain::seal_fields::check_seal_fields;
use crate::domain::symbols::{Placed, Symbols, submodule};
use crate::domain::trait_impls::{StdTrait, TraitImpl, derived, impls_for_linear};

/// Verify effect containment, STM isolation, linear resource consumption (1-to-1), that a
/// `#[linear(ghost)]` holds nothing at run time ([`ghost`](crate::domain::ghost)),
/// graded effect counts (`Effect[n]`), indexed effect state transitions (`Effect(A -> B)`),
/// the static contract attributes ([`no_alloc`](crate::domain::no_alloc),
/// [`no_swallow`](crate::domain::no_swallow),
/// [`no_wildcard_match`](crate::domain::no_wildcard_match)),
/// and vacuous contract warnings (`W0401`: `requires`/`ensures`/`covers` that are always `true`,
/// `requires false` and `covers false`, those that reference no parameter, `self`, `const` generic,
/// or `result`, and a `covers` that references only the verdict of a `#[property]`).
pub fn check_effects(program: &Program) -> Vec<Diagnostic> {
    let symbols = Symbols::of(program);
    let mut diagnostics = Vec::new();
    let impls = impls_for_linear(program, &symbols);
    check_linear_not_copied(program, &symbols, &impls, &mut diagnostics);
    check_ghosts(program, &symbols, &impls, &mut diagnostics);
    check_declared_names(program, None, &mut diagnostics);
    check_mocks(program, None, &symbols, &mut diagnostics);
    check_module_contracts(program, &symbols, &mut diagnostics);
    check_no_alloc(program, &symbols, &mut diagnostics);
    check_no_swallow(program, &symbols, &mut diagnostics);
    check_no_wildcard_match(program, &symbols, &mut diagnostics);
    check_seal_fields(program, &symbols, &mut diagnostics);
    check_port_structs(program, None, &symbols, &mut diagnostics);
    let (all_code, unreadable) = symbols.code_of(program);
    diagnostics.extend(unreadable);

    let ceilings = effect_ceilings(program);
    for placed in all_code {
        let func = &*placed.func;
        let file = symbols.file_of(&placed.module);
        let from = diagnostics.len();
        // A name of its `with` that stands for no effect (`with UnknownPolicy`).
        for UnresolvedEffect { name, why } in &func.unresolved {
            if let Some(why) = why.said(name) {
                let message = format!(
                    "function `{}` names `{name}` in its `with`, {why}",
                    func.name
                );
                diagnostics.push(Diagnostic::new("E0103", message, func.span.line));
            }
        }

        check_handler(&placed, &symbols, &mut diagnostics);
        check_ensures(&placed, &mut diagnostics);
        check_vacuous_contracts(&placed, &mut diagnostics);
        check_handed_ports(&placed, &symbols, &ceilings, &mut diagnostics);

        // STM isolation: STM cannot mix external IO effects.
        if func.effects.contains(&Effect::Stm) {
            for eff in func.effects.iter().filter(|eff| eff.is_external_io()) {
                diagnostics.push(Diagnostic::new(
                    "E0102",
                    format!(
                        "function `{}` declares `STM` together with external IO effect `{eff}`",
                        func.name
                    ),
                    func.span.line,
                ));
            }
        }

        // Async / Blocking exclusion: async functions cannot declare `Blocking` directly.
        let is_async = func.effects.contains(&Effect::Async)
            || func.visibility.split_whitespace().any(|w| w == "async");
        if is_async && func.effects.contains(&Effect::Blocking) {
            diagnostics.push(Diagnostic::new(
                "E0204",
                format!(
                    "async function `{}` declares `Blocking`; offload blocking work via a dedicated handler",
                    func.name
                ),
                func.span.line,
            ));
        }

        match analyze(&placed, &symbols) {
            Ok(analysis) => {
                // What a `with` that is not known would give, or give as `mut`, is not known, too.
                let known = func.unresolved.is_empty();
                diagnostics.extend(
                    analysis
                        .diagnostics
                        .into_iter()
                        .filter(|said| known || !matches!(said.code.as_str(), "E0101" | "E0104")),
                );
            }
            Err(error) => {
                diagnostics.push(Diagnostic::new("E0001", error.to_string(), func.span.line));
            }
        }
        for said in &mut diagnostics[from..] {
            said.file = file.map(str::to_string);
            if placed.is_contract && said.code == "E0101" {
                said.message.push_str(
                    "; a contract speaks of the arguments and of `result`, and uses no effect",
                );
            }
        }
    }

    diagnostics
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
            format!(
                "method `{}` has `with {{ {} }}`, but `{effect}` declares it with `{{ {} }}`",
                func.name,
                say(&func.effects),
                say(&op.given)
            )
        }
    };
    diagnostics.push(Diagnostic::new("E0109", message, func.span.line));
}

fn say(effects: &EffectSet) -> String {
    let specs = effects.specs().map(|spec| {
        let mutable = if spec.is_mut { "mut " } else { "" };
        let grade = match spec.grade {
            EffectGrade::Exact(n) => format!("[{n}]"),
            EffectGrade::Any => String::new(),
        };
        let step = spec.transition.as_ref();
        let step = step.map_or_else(String::new, |step| {
            format!("({} -> {})", step.from, step.to)
        });
        format!("{mutable}{}{grade}{step}", spec.effect)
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
        let unknown = mock
            .effects
            .iter()
            .filter(|name| !symbols.effects.contains_key(*name));
        let mut said: Vec<String> = unknown
            .map(|name| {
                format!(
                    "`{}` is marked as a mock of `{name}`, which is no `#[effect] trait`",
                    mock.ty
                )
            })
            .collect();
        if mock.effects.is_empty() {
            said.push(format!(
                "`{}` is marked as a mock of nothing: write `#[mock(Effect)]`",
                mock.ty
            ));
        }
        let said = said
            .into_iter()
            .map(|said| Diagnostic::new("E0103", said, mock.span.line).in_file(file));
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
                            let said = Diagnostic::new("E0103", message, method.span.line);
                            diagnostics.push(said.in_file(file));
                        }
                    }
                }
            }
            Item::EffectAlias(decl) => {
                for UnresolvedEffect { name, why } in &decl.unresolved {
                    if let Some(why) = why.said(name) {
                        let message = format!("effect alias `{}` names `{name}`, {why}", decl.name);
                        let said = Diagnostic::new("E0103", message, decl.span.line);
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
            Item::EffectStruct(decl) if symbols.held_in(&Effect::parse(&decl.name)).is_empty() => {
                let message = format!(
                    "`#[effect] struct {}` holds no port: none of its fields names an `#[effect] trait`",
                    decl.name
                );
                let said = Diagnostic::new("E0112", message, decl.span.line);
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
    for one in impls {
        let of = match one.of {
            StdTrait::Clone => "Clone",
            StdTrait::Copy => "Copy",
            StdTrait::Drop => continue,
        };
        let message = format!(
            "linear struct `{}` must not implement `{of}`: its value could be used more than once",
            one.name
        );
        let said = Diagnostic::new("E0202", message, one.line);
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
                        "E0202",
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

/// What is lent to be changed is with who asked for it: a method of an `impl Trait for T` has no
/// place to look at it on the way.
fn check_ensures(placed: &Placed<'_>, diagnostics: &mut Vec<Diagnostic>) {
    let func = &*placed.func;
    let looked_at = checked_after(func, CoversIn::Counted);
    let returns = func
        .return_type
        .as_deref()
        .and_then(|ty| syn::parse_str::<syn::Type>(ty).ok());
    let lends = matches!(returns, Some(syn::Type::Reference(lent)) if lent.mutability.is_some());
    if let Some(contract) = looked_at.first().filter(|_| placed.of_trait && lends) {
        let clause = contract.kind.word();
        let message = format!(
            "`{}` lends something to be changed from an `impl Trait for ..`, where its `{clause}` cannot be held to; let a method of the type's own `impl` do it, with the `{clause}` there",
            func.name
        );
        diagnostics.push(Diagnostic::new("E0113", message, contract.span.line));
    }
}

/// Warn (`W0401`) on vacuous `requires` / `ensures` / `covers` contracts across all functions and
/// methods.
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
        diagnostics.push(Diagnostic::warning(
            "W0401",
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
            matches!(of, Some(StdTrait::Clone | StdTrait::Copy))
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
        assert_eq!(diags[0].code, "E0101");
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
        assert_eq!(diags[0].code, "E0102");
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
        assert_eq!(diags[0].code, "E0101");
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
        assert_eq!(diags[0].code, "E0201");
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
        assert_eq!(diags[0].code, "E0301");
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
        assert_eq!(diags[0].code, "E0302");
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
        assert_eq!(diags[0].code, "E0101");
    }

    #[test]
    fn rejects_unknown_effect_alias() {
        let src = r#"
fn orphan() with NoSuchPolicy {}
"#;
        let program = parse_program(src).unwrap();
        let diags = check_effects(&program);
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].code, "E0103");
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
        assert_eq!(diags[0].code, "E0201");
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
        assert_eq!(diags[0].code, "E0302");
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
        assert_eq!(diags[0].code, "E0104");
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
        assert_eq!(diags[0].code, "E0201");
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
        assert_eq!((diags[0].code.as_str(), diags[0].line), ("E0201", 12));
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
        assert_eq!(diags[0].code, "E0202");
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
        assert_eq!((diags[0].code.as_str(), diags[0].line), ("E0101", 6));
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
        assert_eq!(diags[0].code, "E0204");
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
        assert_eq!(diags[0].code, "E0203");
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
        assert_eq!(diags[0].code, "E0201");
    }
}
