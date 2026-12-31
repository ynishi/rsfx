use std::collections::{BTreeMap, BTreeSet};

use syn::spanned::Spanned;

use crate::domain::ast::{
    Attr, Diagnostic, Effect, EffectSet, FnDecl, Item, ModuleContract, Program, Span,
    UnresolvedEffect,
};
use crate::domain::code::RsfxCode;
use crate::domain::contract_check::{
    ContractSubstance, NO_CONTRACT_ATTR, classify_contract, is_no_contract, passed_functions,
};
use crate::domain::opt_out::{self, OptOut, OptOutRule};
use crate::domain::symbols::{Placed, Symbols, macro_at, submodule};

/// `#[no_contract = "..."]`, the opt-out of `#[require_contracts]`.
const NO_CONTRACT: OptOutRule = OptOutRule {
    attr: NO_CONTRACT_ATTR,
    invalid_code: RsfxCode::E0407,
    unneeded_code: RsfxCode::W0402,
};

/// Why a function outside the contract obligation needs no `#[no_contract]`.
const NOT_SUBJECT: &str = "not subject to `#[require_contracts]`";

/// Enforce module-level architecture contracts:
/// - [`E0401`](crate::domain::code::RsfxCode::E0401): an effect of the signature of a function or
///   method, or of a port it takes, that the module does not allow
/// - [`E0403`](crate::domain::code::RsfxCode::E0403): a public function in a
///   `#[require_contracts]` module has no substantive contract (a `requires` or an `ensures`);
///   `#[no_contract = "..."]` exempts a function. A function with an ABI (`extern "C" fn`), which
///   cannot have a contract, needs the opt-out
/// - [`E0407`](crate::domain::code::RsfxCode::E0407): malformed, or an empty reason string
/// - [`W0402`](crate::domain::code::RsfxCode::W0402): outside `#[require_contracts]`, private,
///   redundant with a substantive contract, or duplicated
///
/// The program is given expanded. `E0401` checks the functions and the methods that rsfx parses, and
/// those among the expansions of macros that it would parse if they were written there
/// ([`Placed::is_parsed_function`]): only these can declare an effect.
///
/// `E0403` checks every public function and method with a body, with or without an ABI.
/// `#[no_contract]` is read on every function and method, also on one without a body, which never
/// needs it, but not on one that a macro generates.
///
/// [`deps`](crate::domain::deps) checks `#[deps(..)]`, and [`owned`](crate::domain::owned)
/// `#[owns(..)]`.
pub fn check_module_contracts(
    program: &Program,
    symbols: &Symbols,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let (code, _) = symbols.code_of(program);
    let mut expanded: BTreeMap<&str, Vec<&Placed<'_>>> = BTreeMap::new();
    for placed in code.iter().filter(|placed| is_expanded_function(placed)) {
        expanded.entry(&placed.module).or_default().push(placed);
    }
    let mut passed_through: BTreeMap<&str, Vec<&Placed<'_>>> = BTreeMap::new();
    for placed in code.iter().filter(|placed| is_passed_through(placed)) {
        passed_through
            .entry(&placed.module)
            .or_default()
            .push(placed);
    }

    let root_file = program.file.as_deref();
    walk_module(
        program,
        "",
        root_file,
        None,
        false,
        &expanded,
        &passed_through,
        symbols,
        diagnostics,
    );
}

/// Whether it is a function in Rust that rsfx passes through, written or generated, that
/// [`is_expanded_function`] does not include: only its contract obligation is checked.
fn is_passed_through(placed: &Placed<'_>) -> bool {
    placed.raw_at.is_some() && !placed.nameless && !is_expanded_function(placed)
}

/// Whether a macro of the program expands to it, and it is a function that is checked in written
/// code.
fn is_expanded_function(placed: &Placed<'_>) -> bool {
    placed.expanded_from.is_some() && placed.is_parsed_function
}

#[allow(clippy::too_many_arguments)]
fn walk_module(
    program: &Program,
    mod_path: &str,
    within_file: Option<&str>,
    effect_ceiling: Option<&EffectSet>,
    require_contracts: bool,
    expanded: &BTreeMap<&str, Vec<&Placed<'_>>>,
    passed_through: &BTreeMap<&str, Vec<&Placed<'_>>>,
    symbols: &Symbols,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let file = program.file.as_deref().or(within_file);
    let mod_name = mod_path.rsplit("::").next().unwrap_or(mod_path);

    for item in &program.items {
        match item {
            Item::ModInline {
                name,
                contract,
                program: sub,
                span,
                ..
            } => {
                for UnresolvedEffect { name: effect, why } in &contract.unresolved {
                    if let Some(why) = why.message(effect) {
                        let message = format!(
                            "module `{name}` names `{effect}` in `#[allow_effects(..)]`, {why}"
                        );
                        let diagnostic = Diagnostic::new(RsfxCode::E0103, message, span.line);
                        diagnostics.push(diagnostic.in_file(file));
                    }
                }

                let next_ceiling = narrow_effect_ceiling(effect_ceiling, contract);
                let next_req = require_contracts || contract.require_contracts;
                let next_path = submodule(mod_path, name);

                walk_module(
                    sub,
                    &next_path,
                    file,
                    next_ceiling.as_ref().or(effect_ceiling),
                    next_req,
                    expanded,
                    passed_through,
                    symbols,
                    diagnostics,
                );
            }
            Item::Function(func) => {
                check_fn_against_module_contract(
                    func,
                    mod_name,
                    mod_path,
                    file,
                    effect_ceiling,
                    require_contracts,
                    symbols,
                    diagnostics,
                );
            }
            Item::ImplBlock(block) => {
                for method in &block.methods {
                    check_fn_against_module_contract(
                        method,
                        mod_name,
                        mod_path,
                        file,
                        effect_ceiling,
                        require_contracts,
                        symbols,
                        diagnostics,
                    );
                }
            }
            item => check_declarations(item, file, diagnostics),
        }
    }

    for placed in expanded.get(mod_path).into_iter().flatten() {
        let from = diagnostics.len();
        check_fn_against_module_contract(
            &placed.func,
            mod_name,
            mod_path,
            file,
            effect_ceiling,
            require_contracts,
            symbols,
            diagnostics,
        );
        name_expansion(placed, &mut diagnostics[from..]);
    }

    for placed in passed_through.get(mod_path).into_iter().flatten() {
        let from = diagnostics.len();
        // A generated one is told to move out of the macro first.
        let needs_opt_out = !placed.is_parsed_function && placed.expanded_from.is_none();
        check_contract_obligation(
            &placed.func,
            mod_name,
            file,
            require_contracts,
            needs_opt_out,
            diagnostics,
        );
        name_expansion(placed, &mut diagnostics[from..]);
    }
}

/// Checks the `#[no_contract]` of the functions without a body in an item: they have no obligation.
fn check_declarations(item: &Item, file: Option<&str>, diagnostics: &mut Vec<Diagnostic>) {
    let (text, first_line, members_from) = match item {
        Item::RawRust {
            text,
            span,
            expanded_from: None,
            members_from,
            ..
        } => (text, span.line, members_from),
        Item::EffectTrait(decl) => (&decl.raw_trait, decl.span.line, &decl.members_from),
        _ => return,
    };
    if !text.contains(NO_CONTRACT_ATTR) {
        return;
    }
    // `Symbols::code_of` reports text that does not parse.
    let Ok(read) = syn::parse_str::<syn::File>(text) else {
        return;
    };
    for func in passed_functions(&read.items) {
        if func.has_body || macro_at(members_from, func.name.span()).is_some() {
            continue;
        }
        let opt_outs = func.attrs.iter().filter(|attr| is_no_contract(attr));
        let attrs: Vec<Attr> = opt_outs
            .map(|attr| Attr {
                text: text[attr.span().byte_range()].to_string(),
                span: Span::new(first_line + attr.span().start().line - 1),
                is_inner: false,
            })
            .collect();
        let (name, unneeded) = (func.name.to_string(), Some(NOT_SUBJECT));
        opt_out::check(&name, &attrs, file, &NO_CONTRACT, unneeded, diagnostics);
    }
}

/// Says of the diagnostics of a function which macro generated it, if one did.
fn name_expansion(placed: &Placed<'_>, diagnostics: &mut [Diagnostic]) {
    for diagnostic in diagnostics {
        diagnostic.name_macro(placed.expanded_from.as_deref());
        if placed.expanded_from.is_some() && diagnostic.code == RsfxCode::E0403 {
            diagnostic.message.push_str(
                "; a macro cannot generate a contract, so write the function outside the macro",
            );
        }
    }
}

/// The effect ceiling of each module that has one, by the module's path.
pub fn effect_ceilings(program: &Program) -> BTreeMap<String, EffectSet> {
    let mut ceilings = BTreeMap::new();
    collect_ceilings(program, "", None, &mut ceilings);
    ceilings
}

fn collect_ceilings(
    program: &Program,
    module: &str,
    ceiling: Option<&EffectSet>,
    out: &mut BTreeMap<String, EffectSet>,
) {
    if let Some(ceiling) = ceiling {
        out.insert(module.to_string(), ceiling.clone());
    }
    for item in &program.items {
        if let Item::ModInline {
            name,
            contract,
            program: sub,
            ..
        } = item
        {
            let narrowed = narrow_effect_ceiling(ceiling, contract);
            let inner = submodule(module, name);
            collect_ceilings(sub, &inner, narrowed.as_ref().or(ceiling), out);
        }
    }
}

/// A function without a `with` has the effects of the ports it takes as arguments: the ceiling of
/// its module applies to these too ([`E0401`](crate::domain::code::RsfxCode::E0401)). A handler is
/// exempt: effects are performed there.
pub fn check_port_params(
    placed: &Placed<'_>,
    symbols: &Symbols,
    ceilings: &BTreeMap<String, EffectSet>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let Some(ceiling) = ceilings.get(&placed.module) else {
        return;
    };
    if placed.handles.is_some() {
        return;
    }
    let func = &*placed.func;
    let mut ports = symbols.parameter_ports(placed);
    // A type parameter in the `with` stands for one of the effects that bound it.
    let open = symbols.open_effects(func, &placed.module);
    for (param, bounds) in &open {
        let is_mut = func.effects.get(param).is_some_and(|spec| spec.is_mut);
        for bound in bounds {
            ports.insert_mut(bound.clone(), is_mut);
        }
    }
    // A struct that holds ports has the effects of its ports, unless the module allows the struct
    // by name.
    let structs = ports.iter().chain(func.effects.iter());
    let structs: BTreeSet<Effect> = structs
        .filter(|e| symbols.is_port_struct(e))
        .cloned()
        .collect();
    for effect in structs {
        ports.remove(&effect);
        if !ceiling.contains(&effect) {
            ports.extend_from(&symbols.held_in(&effect));
        }
    }
    for spec in ports.specs() {
        let allowed = ceiling.get(&spec.effect);
        if allowed.is_some_and(|allowed| allowed.is_mut || !spec.is_mut) {
            continue;
        }
        let port = if spec.is_mut { "mutable port" } else { "port" };
        let effect = symbols.shown(&spec.effect, &open);
        diagnostics.push(Diagnostic::new(
            RsfxCode::E0401,
            format!(
                "function `{}` in module `{}` takes a {port} of effect `{effect}`, which is forbidden by `#[allow_effects(...)]`",
                func.name, placed.module
            ),
            func.span.line,
        ));
    }
}

/// Intersect parent and child `#[allow_effects(...)]` ceilings so child modules
/// can only narrow (never widen) their parent's permitted effects.
fn narrow_effect_ceiling(
    parent: Option<&EffectSet>,
    contract: &ModuleContract,
) -> Option<EffectSet> {
    let child = contract.allow_effects.as_ref()?;
    match parent {
        None => Some(child.clone()),
        Some(p) => {
            let mut intersected = EffectSet::empty();
            for spec in child.specs() {
                if let Some(parent_spec) = p.get(&spec.effect) {
                    let mut narrowed = spec.clone();
                    narrowed.is_mut = spec.is_mut && parent_spec.is_mut;
                    intersected.insert_spec(narrowed);
                }
            }
            Some(intersected)
        }
    }
}

/// Whether the effect is a type parameter of the function. The built-in effect of the same name is
/// not one.
fn is_type_param(func: &FnDecl, effect: &Effect) -> bool {
    matches!(effect, Effect::Custom(name) if func.type_params().contains(name))
}

#[allow(clippy::too_many_arguments)]
fn check_fn_against_module_contract(
    func: &FnDecl,
    mod_name: &str,
    mod_path: &str,
    file: Option<&str>,
    effect_ceiling: Option<&EffectSet>,
    require_contracts: bool,
    symbols: &Symbols,
    diagnostics: &mut Vec<Diagnostic>,
) {
    // 1. Effect ceiling (`#[allow_effects(...)]` -> E0401)
    if let Some(ceiling) = effect_ceiling {
        let open = symbols.open_effects(func, mod_path);
        for spec in func.effects.specs() {
            // `check_port_params` checks a type parameter by its bounds, and a struct by its
            // ports.
            if is_type_param(func, &spec.effect) || symbols.is_port_struct(&spec.effect) {
                continue;
            }
            let effect = symbols.shown(&spec.effect, &open);
            match ceiling.get(&spec.effect) {
                None => {
                    diagnostics.push(
                        Diagnostic::new(
                            RsfxCode::E0401,
                            format!(
                                "function `{}` in module `{mod_name}` declares effect `{effect}` which is forbidden by `#[allow_effects(...)]`",
                                func.name
                            ),
                            func.span.line,
                        )
                        .in_file(file),
                    );
                }
                Some(allowed_spec) if spec.is_mut && !allowed_spec.is_mut => {
                    diagnostics.push(
                        Diagnostic::new(
                            RsfxCode::E0401,
                            format!(
                                "function `{}` in module `{mod_name}` declares mutable effect `mut {effect}`, but `#[allow_effects(...)]` only permits immutable `{effect}`",
                                func.name
                            ),
                            func.span.line,
                        )
                        .in_file(file),
                    );
                }
                Some(_) => {}
            }
        }
    }

    // 2. Layer 2 contract obligation (`#[require_contracts]` -> E0403) and `#[no_contract]` (E0407, W0402)
    check_contract_obligation(func, mod_name, file, require_contracts, false, diagnostics);
}

/// `E0403`, `E0407` and `W0402` of one function. `is_foreign`: it has an ABI, so the message asks
/// for the opt-out rather than for a contract.
fn check_contract_obligation(
    func: &FnDecl,
    mod_name: &str,
    file: Option<&str>,
    require_contracts: bool,
    is_foreign: bool,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let is_e0403_target = require_contracts && func.visibility.is_public();
    let has_substantive_contract = func
        .requires_and_ensures()
        .any(|c| matches!(classify_contract(func, c), ContractSubstance::Substantive));

    let unneeded = if !is_e0403_target {
        Some(NOT_SUBJECT)
    } else if has_substantive_contract {
        Some("function already has a substantive contract")
    } else {
        None
    };
    let (name, attrs) = (&func.name, &func.attrs);
    let no_contract = opt_out::check(name, attrs, file, &NO_CONTRACT, unneeded, diagnostics);

    if is_e0403_target && !has_substantive_contract && no_contract == OptOut::Absent {
        let message = if is_foreign {
            format!(
                "public function `{}` in `#[require_contracts]` module `{mod_name}` has an ABI (`extern`), so it cannot have a contract; write `#[no_contract = \"<reason>\"]`",
                func.name
            )
        } else if func.requires_and_ensures().next().is_none() {
            format!(
                "public function `{}` in `#[require_contracts]` module `{mod_name}` must declare at least one `requires` or `ensures` contract",
                func.name
            )
        } else {
            format!(
                "public function `{}` in `#[require_contracts]` module `{mod_name}` has only vacuous contracts; vacuous contracts do not satisfy `#[require_contracts]`",
                func.name
            )
        };
        diagnostics.push(Diagnostic::new(RsfxCode::E0403, message, func.span.line).in_file(file));
    }
}

#[cfg(test)]
mod tests {
    use crate::domain::code::RsfxCode;
    use crate::domain::effect_check::check_effects;
    use crate::domain::parser::parse_program;

    #[test]
    fn enforces_module_allow_effects_ceiling_and_alias() {
        let src = r#"
#[effect]
trait Clock { fn now(&self) -> u64; }
#[effect]
trait Store { fn write(&mut self, v: u64); }

type ReadOnly = { Clock };

#[allow_effects()]
mod domain {
    pub fn ok_pure(x: u64) -> u64 with {} { x + 1 }
    pub fn bad_io() with { Console } { println!("leak"); }
}

#[allow_effects(ReadOnly)]
mod query {
    pub fn ok_clock() -> u64 with { Clock } { Clock::now() }
    pub fn bad_store() with { mut Store } { Store::write(1); }
}
"#;
        let program = parse_program(src).unwrap();
        let diags = check_effects(&program);
        assert_eq!(diags.len(), 2, "unexpected diagnostics: {diags:?}");
        assert!(diags.iter().all(|d| d.code == RsfxCode::E0401));
    }

    #[test]
    fn a_type_parameter_named_like_a_built_in_effect_does_not_allow_that_effect() {
        let src = r#"
#[effect]
trait Store { fn put(&self); }

#[allow_effects(Store)]
mod low {
    use crate::Store;
    pub fn f<Clock: Store>() with { Clock, std::Clock } {}
}
"#;
        let program = parse_program(src).unwrap();
        let diags = check_effects(&program);
        assert_eq!(diags.len(), 1, "unexpected diagnostics: {diags:?}");
        assert_eq!(diags[0].code, RsfxCode::E0401);
        assert!(
            diags[0].message.contains("declares effect `std::Clock`"),
            "{diags:?}"
        );
    }

    #[test]
    fn enforces_require_contracts_on_pub_functions() {
        let src = r#"
#[require_contracts]
mod billing {
    pub fn ok_charge(amt: u64) -> u64 requires amt > 0 { amt }
    pub fn missing_contract(amt: u64) -> u64 { amt }
    fn private_helper(x: u64) -> u64 { x }
}
"#;
        let program = parse_program(src).unwrap();
        let diags = check_effects(&program);
        assert_eq!(diags.len(), 1, "unexpected diagnostics: {diags:?}");
        assert_eq!(diags[0].code, RsfxCode::E0403);
        assert!(diags[0].message.contains("missing_contract"));
    }

    #[test]
    fn scopes_effect_aliases_per_module_without_overwriting() {
        let src = r#"
#[effect]
trait ShelfStore { fn put(&mut self); }
#[effect]
trait LedgerStore { fn append(&mut self); }

mod shelving {
    type Write = { mut ShelfStore };
    pub fn ok_shelf() with Write {
        ShelfStore::put();
    }
}

mod deciding {
    type Write = { mut LedgerStore };
    pub fn ok_ledger() with Write {
        LedgerStore::append();
    }
}
"#;
        let program = parse_program(src).unwrap();
        let diags = check_effects(&program);
        assert!(diags.is_empty(), "unexpected diagnostics: {diags:?}");
    }
}
