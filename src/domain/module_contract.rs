use std::collections::{BTreeMap, BTreeSet};

use crate::domain::ast::{
    Diagnostic, Effect, EffectSet, FnDecl, Item, ModuleContract, Program, UnresolvedEffect,
};
use crate::domain::body::parse_body;
use crate::domain::code::RsfxCode;
use crate::domain::contract_check::{ContractSubstance, NO_CONTRACT_ATTR, classify_contract};
use crate::domain::opt_out::{self, OptOut, OptOutRule};
use crate::domain::symbols::{Placed, Symbols, is_within, submodule};

/// `#[no_contract = "..."]`, the opt-out of `#[require_contracts]`.
const NO_CONTRACT: OptOutRule = OptOutRule {
    attr: NO_CONTRACT_ATTR,
    invalid_code: RsfxCode::E0407,
    unneeded_code: RsfxCode::W0402,
};

/// Enforce module-level architecture contracts:
/// - [`E0401`](crate::domain::code::RsfxCode::E0401): an effect of the signature of a function or
///   method, or of a port it takes, that the module does not allow
/// - [`E0403`](crate::domain::code::RsfxCode::E0403): a public function in a
///   `#[require_contracts]` module has no substantive contract (a `requires` or an `ensures`);
///   `#[no_contract = "..."]` exempts a function. A function with an ABI (`extern "C" fn`), which
///   cannot have a contract, needs the opt-out
/// - [`E0405`](crate::domain::code::RsfxCode::E0405): an owned child type is constructed outside
///   its owning module
/// - [`E0406`](crate::domain::code::RsfxCode::E0406): the ownership graph has a cycle, several
///   roots, or none
/// - [`E0407`](crate::domain::code::RsfxCode::E0407): malformed, or an empty reason string
/// - [`W0402`](crate::domain::code::RsfxCode::W0402): outside `#[require_contracts]`, private,
///   redundant with a substantive contract, or duplicated
///
/// The program is given expanded. `E0401` and `E0405` check the functions and the methods that
/// rsfx parses, and those among the expansions of macros that it would parse if they were written
/// there ([`Placed::is_parsed_function`]). They do not check, whether written or generated: a
/// function with an ABI (`extern "C" fn`), a default method of a trait, a method in the `impl` of a
/// trait (unless the `impl` is written with the syntax of rsfx), and the value of a `const` or a
/// `static`.
///
/// `E0403` checks every public function and method with a body, with or without an ABI.
/// `#[no_contract]` is read on every function and method, but not on one that a macro generates.
///
/// [`deps`](crate::domain::deps) checks `#[deps(..)]`.
pub fn check_module_contracts(
    program: &Program,
    symbols: &Symbols,
    diagnostics: &mut Vec<Diagnostic>,
) {
    // Build owned child-type table across all `#[owns(...)]` modules and validate DAG + unique root.
    let mut owned_children: BTreeMap<String, String> = BTreeMap::new();
    check_ownership_graphs(
        program,
        "",
        program.file.as_deref(),
        &mut owned_children,
        diagnostics,
    );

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
        &owned_children,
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

/// Validate `#[owns(...)]` ownership graphs (DAG + unique root) and register non-root child types.
fn check_ownership_graphs(
    program: &Program,
    parent_path: &str,
    within_file: Option<&str>,
    owned_children: &mut BTreeMap<String, String>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let file = program.file.as_deref().or(within_file);
    for item in &program.items {
        let Item::ModInline {
            name,
            contract,
            program: sub,
            span,
            ..
        } = item
        else {
            continue;
        };
        let mod_path = submodule(parent_path, name);
        let sub_file = sub.file.as_deref().or(file);

        if let Some(owns) = &contract.owns
            && !owns.is_empty()
        {
            let edges = extract_ownership_edges(sub, owns);
            if let Some(cycle) = find_ownership_cycle(owns, &edges) {
                diagnostics.push(
                    Diagnostic::new(
                        RsfxCode::E0406,
                        format!(
                            "module `{mod_path}` has cyclic `#[owns(...)]` ownership: {}",
                            cycle.join(" -> ")
                        ),
                        span.line,
                    )
                    .in_file(sub_file),
                );
            } else {
                let mut in_degree: BTreeMap<&str, usize> =
                    owns.iter().map(|t| (t.as_str(), 0)).collect();
                for targets in edges.values() {
                    for target in targets {
                        if let Some(deg) = in_degree.get_mut(target.as_str()) {
                            *deg += 1;
                        }
                    }
                }
                let roots: Vec<&str> = in_degree
                    .iter()
                    .filter(|&(_, &deg)| deg == 0)
                    .map(|(&ty, _)| ty)
                    .collect();

                if roots.len() != 1 {
                    diagnostics.push(
                        Diagnostic::new(
                            RsfxCode::E0406,
                            format!(
                                "module `{mod_path}` must have exactly one aggregate root in `#[owns(...)]`, found {} ({})",
                                roots.len(),
                                roots.join(", ")
                            ),
                            span.line,
                        )
                        .in_file(sub_file),
                    );
                } else {
                    let root = roots[0];
                    for ty in owns {
                        if ty != root {
                            owned_children.insert(ty.clone(), mod_path.clone());
                        }
                    }
                }
            }
        }

        check_ownership_graphs(sub, &mod_path, sub_file, owned_children, diagnostics);
    }
}

fn extract_ownership_edges(
    program: &Program,
    owns: &BTreeSet<String>,
) -> BTreeMap<String, BTreeSet<String>> {
    let mut edges: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for item in &program.items {
        let raw = match item {
            Item::RawRust { text, .. } => text.as_str(),
            Item::LinearStruct(decl, _) => decl.raw_struct.as_str(),
            _ => continue,
        };
        // The expansion of a macro may be several items.
        let Ok(parsed) = syn::parse_str::<syn::File>(raw) else {
            continue;
        };
        for item in parsed.items {
            let (owner, fields) = match item {
                syn::Item::Struct(s) => (s.ident, vec![s.fields]),
                syn::Item::Enum(e) => {
                    let variants = e.variants.into_iter();
                    (e.ident, variants.map(|variant| variant.fields).collect())
                }
                _ => continue,
            };
            let owner = owner.to_string();
            if !owns.contains(&owner) {
                continue;
            }
            let mut targets = BTreeSet::new();
            for field in fields.iter().flatten() {
                collect_owned_type_refs(&field.ty, owns, &mut targets);
            }
            edges.entry(owner).or_default().extend(targets);
        }
    }
    edges
}

fn collect_owned_type_refs(ty: &syn::Type, owns: &BTreeSet<String>, out: &mut BTreeSet<String>) {
    match ty {
        syn::Type::Path(tp) => {
            if let Some(last) = tp.path.segments.last() {
                let name = last.ident.to_string();
                if owns.contains(&name) {
                    out.insert(name);
                }
                if let syn::PathArguments::AngleBracketed(args) = &last.arguments {
                    for arg in &args.args {
                        if let syn::GenericArgument::Type(inner) = arg {
                            collect_owned_type_refs(inner, owns, out);
                        }
                    }
                }
            }
        }
        syn::Type::Tuple(t) => {
            for elem in &t.elems {
                collect_owned_type_refs(elem, owns, out);
            }
        }
        syn::Type::Array(a) => collect_owned_type_refs(&a.elem, owns, out),
        syn::Type::Slice(s) => collect_owned_type_refs(&s.elem, owns, out),
        syn::Type::Paren(p) => collect_owned_type_refs(&p.elem, owns, out),
        syn::Type::Group(g) => collect_owned_type_refs(&g.elem, owns, out),
        _ => {}
    }
}

fn find_ownership_cycle(
    owns: &BTreeSet<String>,
    edges: &BTreeMap<String, BTreeSet<String>>,
) -> Option<Vec<String>> {
    // 0 = unvisited, 1 = visiting, 2 = done
    let mut color: BTreeMap<&str, u8> = owns.iter().map(|t| (t.as_str(), 0)).collect();
    let mut stack = Vec::new();
    for start in owns {
        if color[start.as_str()] == 0
            && let Some(cycle) = dfs_cycle(start, edges, &mut color, &mut stack)
        {
            return Some(cycle);
        }
    }
    None
}

fn dfs_cycle<'a>(
    node: &'a str,
    edges: &'a BTreeMap<String, BTreeSet<String>>,
    color: &mut BTreeMap<&'a str, u8>,
    stack: &mut Vec<&'a str>,
) -> Option<Vec<String>> {
    color.insert(node, 1);
    stack.push(node);
    if let Some(neighbors) = edges.get(node) {
        for next in neighbors {
            let next_str = next.as_str();
            match color.get(next_str).copied().unwrap_or(0) {
                1 => {
                    let pos = stack.iter().position(|&n| n == next_str).unwrap_or(0);
                    let mut cycle: Vec<String> =
                        stack[pos..].iter().map(|s| (*s).to_string()).collect();
                    cycle.push(next.clone());
                    return Some(cycle);
                }
                0 => {
                    if let Some(cycle) = dfs_cycle(next_str, edges, color, stack) {
                        return Some(cycle);
                    }
                }
                _ => {}
            }
        }
    }
    stack.pop();
    color.insert(node, 2);
    None
}

#[allow(clippy::too_many_arguments)]
fn walk_module(
    program: &Program,
    mod_path: &str,
    within_file: Option<&str>,
    effect_ceiling: Option<&EffectSet>,
    require_contracts: bool,
    owned_children: &BTreeMap<String, String>,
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
                    owned_children,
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
                    owned_children,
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
                        owned_children,
                        symbols,
                        diagnostics,
                    );
                }
            }
            _ => {}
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
            owned_children,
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
    owned_children: &BTreeMap<String, String>,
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
    // 3. External construction of owned child entities (`#[owns(...)]` -> E0405)
    if !owned_children.is_empty() {
        check_external_owned_construction(func, mod_path, file, owned_children, diagnostics);
    }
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
        Some("not subject to `#[require_contracts]`")
    } else if has_substantive_contract {
        Some("function already has a substantive contract")
    } else {
        None
    };
    let no_contract = opt_out::check(func, file, &NO_CONTRACT, unneeded, diagnostics);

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

fn check_external_owned_construction(
    func: &FnDecl,
    current_mod_path: &str,
    file: Option<&str>,
    owned_children: &BTreeMap<String, String>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let Ok(parsed) = parse_body(&func.body, func.body_span.line) else {
        return;
    };
    let mut hits = Vec::new();
    scan_block_for_owned_construct(&parsed.block, owned_children, &mut hits);
    for (ty_name, owner_mod, rel_line) in hits {
        if !is_within(current_mod_path, &owner_mod) {
            let line = func.body_span.line + rel_line.saturating_sub(1);
            diagnostics.push(
                Diagnostic::new(
                    RsfxCode::E0405,
                    format!(
                        "function `{}` constructs owned type `{ty_name}` outside its owning module `{owner_mod}`",
                        func.name
                    ),
                    line,
                )
                .in_file(file),
            );
        }
    }
}

fn scan_block_for_owned_construct(
    block: &syn::Block,
    owned_children: &BTreeMap<String, String>,
    hits: &mut Vec<(String, String, usize)>,
) {
    for stmt in &block.stmts {
        match stmt {
            syn::Stmt::Local(local) => {
                if let Some(init) = &local.init {
                    scan_expr_for_owned_construct(&init.expr, owned_children, hits);
                    if let Some((_, diverge)) = &init.diverge {
                        scan_expr_for_owned_construct(diverge, owned_children, hits);
                    }
                }
            }
            syn::Stmt::Expr(expr, _) => {
                scan_expr_for_owned_construct(expr, owned_children, hits);
            }
            _ => {}
        }
    }
}

fn scan_expr_for_owned_construct(
    expr: &syn::Expr,
    owned_children: &BTreeMap<String, String>,
    hits: &mut Vec<(String, String, usize)>,
) {
    use syn::Expr;
    match expr {
        Expr::Struct(s) => {
            if let Some(last) = s.path.segments.last() {
                let name = last.ident.to_string();
                if let Some(owner) = owned_children.get(&name) {
                    hits.push((name, owner.clone(), last.ident.span().start().line));
                }
            }
            for f in &s.fields {
                scan_expr_for_owned_construct(&f.expr, owned_children, hits);
            }
            if let Some(rest) = &s.rest {
                scan_expr_for_owned_construct(rest, owned_children, hits);
            }
        }
        Expr::Call(call) => {
            if let Expr::Path(ep) = &*call.func {
                let segs: Vec<&syn::PathSegment> = ep.path.segments.iter().collect();
                // Direct tuple struct `Record(...)` or associated constructor `Record::new(...)`
                if let Some(last) = segs.last() {
                    let last_name = last.ident.to_string();
                    if let Some(owner) = owned_children.get(&last_name) {
                        hits.push((last_name, owner.clone(), last.ident.span().start().line));
                    } else if segs.len() >= 2 {
                        let ty_seg = segs[segs.len() - 2];
                        let ty_name = ty_seg.ident.to_string();
                        if let Some(owner) = owned_children.get(&ty_name) {
                            hits.push((ty_name, owner.clone(), ty_seg.ident.span().start().line));
                        }
                    }
                }
            } else {
                scan_expr_for_owned_construct(&call.func, owned_children, hits);
            }
            for arg in &call.args {
                scan_expr_for_owned_construct(arg, owned_children, hits);
            }
        }
        Expr::Block(b) => scan_block_for_owned_construct(&b.block, owned_children, hits),
        Expr::If(i) => {
            scan_expr_for_owned_construct(&i.cond, owned_children, hits);
            scan_block_for_owned_construct(&i.then_branch, owned_children, hits);
            if let Some((_, el)) = &i.else_branch {
                scan_expr_for_owned_construct(el, owned_children, hits);
            }
        }
        Expr::Match(m) => {
            scan_expr_for_owned_construct(&m.expr, owned_children, hits);
            for arm in &m.arms {
                scan_expr_for_owned_construct(&arm.body, owned_children, hits);
            }
        }
        Expr::Return(r) => {
            if let Some(e) = &r.expr {
                scan_expr_for_owned_construct(e, owned_children, hits);
            }
        }
        Expr::Paren(p) => scan_expr_for_owned_construct(&p.expr, owned_children, hits),
        Expr::Reference(r) => scan_expr_for_owned_construct(&r.expr, owned_children, hits),
        Expr::Try(t) => scan_expr_for_owned_construct(&t.expr, owned_children, hits),
        Expr::Closure(c) => scan_expr_for_owned_construct(&c.body, owned_children, hits),
        Expr::MethodCall(mc) => {
            scan_expr_for_owned_construct(&mc.receiver, owned_children, hits);
            for arg in &mc.args {
                scan_expr_for_owned_construct(arg, owned_children, hits);
            }
        }
        _ => {}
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

    #[test]
    fn derives_aggregate_root_from_owns_and_blocks_external_construction() {
        let src = r#"
#[owns(Ledger, Record)]
mod deciding {
    pub struct Record { pub id: u64 }
    pub struct Ledger { pub records: Vec<Record> }

    pub fn ok_inside() -> Ledger {
        Ledger { records: vec![Record { id: 1 }] }
    }
}

mod outsider {
    use crate::deciding::Record;
    pub fn bad_outside() -> Record {
        Record { id: 99 }
    }
}
"#;
        let program = parse_program(src).unwrap();
        let diags = check_effects(&program);
        assert_eq!(diags.len(), 1, "unexpected diagnostics: {diags:?}");
        assert_eq!(diags[0].code, RsfxCode::E0405);
        assert!(diags[0].message.contains("Record"));
    }

    #[test]
    fn rejects_cyclic_and_multi_root_ownership_graphs() {
        let cyclic = r#"
#[owns(A, B)]
mod bad_cycle {
    pub struct A { pub b: Box<B> }
    pub struct B { pub a: Box<A> }
}
"#;
        let diags = check_effects(&parse_program(cyclic).unwrap());
        assert_eq!(diags.len(), 1, "unexpected diagnostics: {diags:?}");
        assert_eq!(diags[0].code, RsfxCode::E0406);
        assert!(diags[0].message.contains("cyclic"));

        let multi_root = r#"
#[owns(Ledger, Orphan)]
mod bad_roots {
    pub struct Ledger { pub id: u64 }
    pub struct Orphan { pub id: u64 }
}
"#;
        let diags = check_effects(&parse_program(multi_root).unwrap());
        assert_eq!(diags.len(), 1, "unexpected diagnostics: {diags:?}");
        assert_eq!(diags[0].code, RsfxCode::E0406);
        assert!(diags[0].message.contains("exactly one aggregate root"));
    }
}
