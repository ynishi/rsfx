//! The program of `rsfx test`: it makes inputs, the same each time, for every `#[property]` and for
//! every function that says what it `ensures` or `covers`, and calls it with them.
//!
//! # What a function `covers`
//!
//! A `covers` is looked at in the function itself, behind what it `ensures` and with the same
//! names: `result`, and the arguments as an `ensures` sees them (one that is given by value has to
//! be `Clone`). Each has to be met by at least one case:
//!
//! ```text
//! a case that passes     counted once for each `covers` that was met in it
//! no case that passes    NOT TESTED, a failure, also where nobody asked for the test
//! a `covers` met by none UNCOVERED, a failure
//! all met                PASS or SMOKE as without them, and how many cases met each
//! ```
//!
//! - Not counted are inputs that do not meet the `requires`, those a `#[property]` says nothing of
//!   (`None`), and what runs to make a counterexample smaller.
//! - An expression that panics is not met in that case; how often it did is said beside it.
//! - A call from another function, or from the function itself, counts, too. Of a `const fn` only
//!   the calls of the test count: what checks it stands beside it.
//! - The inputs are the same each time. A condition that is rarely met needs more of them:
//!   `#[property(cases = N)]` or `--cases`.
//! - A function that cannot be tried is `SKIPPED` as any other.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Result, bail};
use proc_macro2::{TokenStream, TokenTree};
use quote::ToTokens;

use crate::domain::ast::{
    Attr, Contract, ContractKind, Effect, EffectTraitDecl, FnDecl, Item, Program,
};
use crate::domain::cfg;
use crate::domain::changes::Changes;
use crate::domain::contract_check::{
    ContractSubstance, Verdict, body_has_assertion, classify_contract, verdict_of,
};
use crate::domain::fitted::Fitted;
use crate::domain::lower::{CoversIn, LoweredRust, checking_name, cover_id, lower_with, renamed};
use crate::domain::own_types::{Given, OwnTypes};
use crate::domain::reach::{Site, Sites, marked};
use crate::domain::symbols::{Open, Placed, Symbols, head_of, submodule};

/// Whether a PBT target verifies a substantive property or only checks for absence of panics.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PropertyKind {
    Verified,
    Smoke,
}

impl PropertyKind {
    fn prelude_expr(self) -> &'static str {
        match self {
            Self::Verified => "crate::__RsfxKind::Verified",
            Self::Smoke => "crate::__RsfxKind::Smoke",
        }
    }
}

/// Classify whether a PBT target verifies a substantive property or is a no-panic smoke check.
pub fn classify_property(func: &FnDecl, is_asked: bool) -> PropertyKind {
    let has_substantive_ensures = func.contracts.iter().any(|c| {
        c.kind == ContractKind::Ensures
            && matches!(classify_contract(func, c), ContractSubstance::Substantive)
    });
    if has_substantive_ensures {
        return PropertyKind::Verified;
    }
    if is_asked && (verdict_of(func, true).is_some() || body_has_assertion(func)) {
        return PropertyKind::Verified;
    }
    PropertyKind::Smoke
}

/// Configuration parsed from `#[property]` or `#[property(cases = N, seed = S)]`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PropertyConfig {
    pub cases: usize,
    pub seed: u64,
}

impl Default for PropertyConfig {
    fn default() -> Self {
        Self {
            cases: 1000,
            seed: 1,
        }
    }
}

/// Generated standalone Rust binary source for deterministic property-based testing.
#[derive(Debug, Clone)]
pub struct LoweredPbt {
    pub code: String,
    /// The program in it, by the lines of `code`.
    pub base: LoweredRust,
    pub properties: Vec<String>,
}

/// What the one who runs the tests asks for.
#[derive(Debug, Clone, Default)]
pub struct Asked {
    pub cases: Option<usize>,
    pub seed: Option<u64>,
    /// Only what has this in its name.
    pub only: Option<String>,
}

impl Asked {
    /// Whether what has this name is asked for.
    fn has(&self, name: &str) -> bool {
        let only = self.only.as_deref();
        only.is_none_or(|only| name.contains(only))
    }
}

/// What a program has to try, and to try with, in other ways its `#[cfg(..)]`s can go.
#[derive(Debug, Default)]
pub struct LeftOut {
    /// The names of what would be tried.
    names: Vec<String>,
    /// The effects of each mock.
    mocks: Vec<Vec<Effect>>,
}

impl LeftOut {
    /// What `whole` has, and the program that is there has not.
    pub fn of(whole: &Program, there: &Program) -> Self {
        let [mut all, there] = [whole, there].map(|program| {
            let symbols = Symbols::of(program);
            let mut all = Self::default();
            all.collect(program, "", &symbols);
            all
        });
        all.names.retain(|name| !there.names.contains(name));
        all.mocks.retain(|mock| !there.mocks.contains(mock));
        all
    }

    fn collect(&mut self, program: &Program, module: &str, symbols: &Symbols) {
        for mock in &program.mocks {
            let effects = mock.of.effects().iter();
            let effects = effects.filter_map(|name| symbols.effects.get(name));
            self.mocks.push(effects.cloned().collect());
        }
        let is_tried = |func: &FnDecl| func.is_tried() || func.attrs.iter().any(Attr::is_property);
        for item in &program.items {
            let placed = match item {
                Item::Function(func) => vec![Placed::function(func, module)],
                Item::ImplBlock(block) => symbols.methods_of(block, module),
                Item::ModInline { name, program, .. } => {
                    self.collect(program, &submodule(module, name), symbols);
                    continue;
                }
                _ => continue,
            };
            let tried = placed.iter().filter(|placed| is_tried(&placed.func));
            self.names.extend(tried.map(name_of));
        }
    }
}

/// What a property is called where it is spoken of.
fn name_of(placed: &Placed<'_>) -> String {
    let owner = placed.owner.as_deref().unwrap_or("");
    let parts = [placed.module.as_str(), owner, &placed.func.name];
    let parts = parts.into_iter().filter(|part| !part.is_empty());
    parts.collect::<Vec<_>>().join("::")
}

/// Lower an `.rsfx` program into a deterministic PBT runner binary with SplitMix64 PRNG,
/// `requires` filtering, shrinking, and automatic `Clock`/`Draw` mocks. It is the program that is
/// there where the runner is to run; what is not is `left_out`.
pub fn lower_to_pbt(program: &Program, left_out: &LeftOut, asked: &Asked) -> Result<LoweredPbt> {
    let (program, sites) = &marked(program);
    let symbols = Symbols::of(program);
    let changes = Changes::of(program, &symbols);
    let mut walk = Walk {
        sites,
        left_out,
        symbols: &symbols,
        own: OwnTypes::of(program, &symbols),
        needed: BTreeSet::new(),
        asked,
        mocked: mocked_effects(program),
        properties: Vec::new(),
        skipped: Vec::new(),
        at_end: BTreeMap::new(),
        mocks: Vec::new(),
        declared: BTreeMap::new(),
        used_mocks: Vec::new(),
        modules: BTreeMap::new(),
    };
    walk.collect_mocks(program, "", "");
    walk.module(program, "")?;
    // The runner says of those that it did not run them.
    let names = left_out.names.iter().filter(|name| asked.has(name));
    walk.properties.extend(names.cloned());
    if let Some(only) = &asked.only
        && walk.properties.is_empty()
        && walk.skipped.is_empty()
    {
        bail!("nothing that `rsfx test` tries has `{only}` in its name");
    }
    walk.mocks_at_end();
    let Walk {
        properties,
        skipped,
        mut at_end,
        own,
        needed,
        ..
    } = walk;
    for (module, makers) in own.makers(needed) {
        at_end.entry(module).or_default().push_str(&makers);
    }
    let skipped: String = skipped
        .iter()
        .map(|(name, why)| format!("({name:?}, {why:?}.to_string()), "))
        .collect();

    let base = lower_with(program, &changes, CoversIn::Counted, &at_end);
    // Rename any user `fn main(` so the PBT runner provides the executable entry point.
    let base_renamed = base.code.replace("fn main(", "fn __rsfx_user_main(");

    let mut out = String::new();
    out.push_str("#![allow(dead_code, unused_variables, unused_imports, unused_mut, unused_parens, private_interfaces)]\n");
    out.push_str(&base_renamed);
    out.push_str("\n// --- rsfx deterministic PBT harness ---\n");
    out.push_str(PBT_RUNTIME_PRELUDE);
    out.push_str(&format!(
        r#"
fn main() {{
    std::panic::set_hook(Box::new(__rsfx_keep));
    let all: &[&str] = &{properties:?};
    let mut skipped: Vec<(&str, String)> = vec![{skipped}];
    let mut mocks = Vec::new();
    __rsfx_mocks(&mut mocks);
    let _ = __RSFX_MOCKS.set(mocks);
    let mut run: Vec<(&'static str, __RsfxKind, fn() -> Result<bool, String>)> = Vec::new();
    __rsfx_tests(&mut run);
    let left_out = all.iter().filter(|name| run.iter().all(|(ran, _, _)| ran != *name));
    skipped.extend(left_out.map(|name| (*name, "its `cfg` leaves it out".to_string())));
    let mut failed = 0usize;
    let mut tried = 0usize;
    let mut smoked = 0usize;
    for ((name, kind, _), (said, lines)) in run.iter().zip(__rsfx_run_all(&run)) {{
        for (is_error, line) in lines {{
            if is_error {{ eprintln!("{{line}}") }} else {{ println!("{{line}}") }}
        }}
        match said {{
            Ok(true) => match kind {{
                __RsfxKind::Verified => tried += 1,
                __RsfxKind::Smoke => smoked += 1,
            }},
            Ok(false) => {{ failed += 1; eprintln!("FAIL {{name}}"); }}
            Err(why) => skipped.push((*name, why)),
        }}
    }}
    for (name, why) in &skipped {{
        eprintln!("SKIPPED {{name}}: {{why}}");
    }}
    if failed > 0 {{ std::process::exit(1); }}
    match (tried, smoked, skipped.len()) {{
        (0, 0, 0) => println!("NO PROPERTY TESTS"),
        // Nothing was tested, though something was to be.
        (0, 0, _) => std::process::exit(1),
        (ran, 0, 0) => println!("ALL {{ran}} PROPERTY TEST(S) PASSED"),
        (ran, 0, not) => println!("{{ran}} PROPERTY TEST(S) PASSED, {{not}} SKIPPED"),
        (ran, smk, 0) => println!("{{ran}} PROPERTY TEST(S) PASSED, {{smk}} SMOKE CHECK(S) PASSED"),
        (ran, smk, not) => println!("{{ran}} PROPERTY TEST(S) PASSED, {{smk}} SMOKE CHECK(S) PASSED, {{not}} SKIPPED"),
    }}
}}
"#
    ));

    Ok(LoweredPbt {
        code: out,
        // One line stands before it.
        base: base.moved_by(1),
        properties,
    })
}

/// A handler `rsfx test` has of its own: a `Clock` or a `Draw` with the one method it has.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BuiltInMock {
    Clock,
    Draw,
}

impl BuiltInMock {
    /// Its `impl`, to stand beside the trait.
    fn handler(self) -> &'static str {
        match self {
            Self::Clock => {
                "\nimpl Clock for crate::__RsfxSimClock {\n    fn now(&self) -> u64 { self.0 }\n}\n"
            }
            Self::Draw => {
                "\nimpl Draw for crate::__RsfxSimDraw {\n    fn next_u64(&mut self) -> u64 { self.0.next_u64() }\n}\n"
            }
        }
    }
}

/// Which built-in mock each effect trait of the program has.
fn mocked_effects(program: &Program) -> BTreeMap<Effect, Option<BuiltInMock>> {
    fn collect(program: &Program, mocked: &mut BTreeMap<Effect, Option<BuiltInMock>>) {
        for item in &program.items {
            match item {
                Item::EffectTrait(decl) => {
                    let fits = mock_of(decl);
                    let known = mocked.entry(decl.effect.clone()).or_insert(fits);
                    // Of one that is declared more than once, each has to fit.
                    *known = known.and(fits);
                }
                Item::ModInline { program, .. } => collect(program, mocked),
                _ => {}
            }
        }
    }
    let mut mocked = BTreeMap::new();
    collect(program, &mut mocked);
    mocked
}

/// The built-in mock that can handle an effect trait.
fn mock_of(decl: &EffectTraitDecl) -> Option<BuiltInMock> {
    let [method] = decl.methods.as_slice() else {
        return None;
    };
    let read = syn::parse_str::<syn::ItemTrait>(&decl.raw_trait).ok()?;
    // What else it has (a type, a constant), or is, the mock has not.
    let alone = read.items.len() == 1
        && read.generics.params.is_empty()
        && read.supertraits.iter().all(|bound| match bound {
            syn::TypeParamBound::Trait(bound) => {
                let name = bound
                    .path
                    .segments
                    .last()
                    .map(|last| last.ident.to_string());
                matches!(name.as_deref(), Some("Send" | "Sync"))
            }
            _ => true,
        });
    let plain = match read.items.first() {
        Some(syn::TraitItem::Fn(method)) => {
            method.sig.inputs.len() == 1 && method.sig.asyncness.is_none()
        }
        _ => false,
    };
    if !alone
        || !plain
        || !method.effects.is_empty()
        || method.return_type.as_deref() != Some("u64")
    {
        return None;
    }
    match (decl.name.as_str(), method.name.as_str(), method.takes_mut) {
        ("Clock", "now", false) => Some(BuiltInMock::Clock),
        ("Draw", "next_u64", true) => Some(BuiltInMock::Draw),
        _ => None,
    }
}

/// Goes through the modules of a program for its properties.
struct Walk<'a> {
    sites: &'a Sites,
    left_out: &'a LeftOut,
    symbols: &'a Symbols,
    own: OwnTypes<'a>,
    /// The types of the program that inputs are made of.
    needed: BTreeSet<(String, String)>,
    asked: &'a Asked,
    /// The built-in mock of each effect trait of the program.
    mocked: BTreeMap<Effect, Option<BuiltInMock>>,
    properties: Vec<String>,
    /// The properties that cannot be run, and why.
    skipped: Vec<(String, String)>,
    /// What stands at the end of each module: there a runner sees what the property sees.
    at_end: BTreeMap<String, String>,
    mocks: Vec<Mock>,
    /// Where each effect trait is declared: `crate::ports::Store`.
    declared: BTreeMap<Effect, String>,
    /// The mocks that stand for a handler somewhere, with the effect; a place in it is an id.
    used_mocks: Vec<(usize, Effect)>,
    /// The `#[cfg(..)]` of every module.
    modules: BTreeMap<String, String>,
}

/// A type of the program that is marked `#[mock(..)]`.
struct Mock {
    module: String,
    ty: String,
    cfg: String,
    effects: Vec<Effect>,
}

/// A mock as it stands for the handler of one capability.
struct UsedMock {
    id: usize,
    effect: Effect,
    is_mut: bool,
    /// The trait, from everywhere.
    of: String,
}

impl Walk<'_> {
    fn collect_mocks(&mut self, program: &Program, module: &str, cfg: &str) {
        self.modules.insert(module.to_string(), cfg.to_string());
        for mock in &program.mocks {
            self.mocks.push(Mock {
                module: module.to_string(),
                ty: mock.ty.clone(),
                cfg: mock.cfg.clone(),
                effects: mock
                    .of
                    .effects()
                    .iter()
                    .filter_map(|name| self.symbols.effects.get(name))
                    .cloned()
                    .collect(),
            });
        }
        for item in &program.items {
            match item {
                Item::EffectTrait(decl) => {
                    let path = submodule(module, &decl.name);
                    self.declared
                        .insert(decl.effect.clone(), format!("crate::{path}"));
                }
                Item::ModInline {
                    attrs,
                    name,
                    program,
                    ..
                } => {
                    self.collect_mocks(program, &submodule(module, name), &cfg::text_in(attrs));
                }
                _ => {}
            }
        }
    }

    /// The marked type that handles an effect: itself, or one that brings it.
    fn mock_for(&self, effect: &Effect) -> Option<usize> {
        let handles = |mock: &Mock| {
            mock.effects
                .iter()
                .any(|of| self.symbols.covers(of, effect))
        };
        self.declared.get(effect)?;
        self.mocks.iter().position(handles)
    }

    /// The marked types that stand for the handlers of a function; `Err` with why they cannot.
    fn mocks_of(&mut self, func: &FnDecl) -> Result<Vec<UsedMock>, String> {
        let mut used: Vec<(usize, UsedMock)> = Vec::new();
        for (effect, is_mut) in self.symbols.capabilities(&func.effects, &Open::new()) {
            let Some(at) = self.mock_for(&effect) else {
                continue;
            };
            let mock = &self.mocks[at];
            // Each is a value of its own: what one of them keeps, the other does not see.
            if let Some((_, other)) = used
                .iter()
                .find(|(other, one)| *other == at && (one.is_mut || is_mut))
            {
                return Err(format!(
                    "its mock `{}` would stand for `{}` and for `{effect}` as two values",
                    mock.ty, other.effect
                ));
            }
            let ty: syn::Type = syn::parse_str(&mock.ty).map_err(|error| error.to_string())?;
            let needed = self.own.needed(&ty, &mock.module, None);
            self.needed
                .extend(needed.map_err(|why| format!("of its mock, {why}"))?);
            let id = self
                .used_mocks
                .iter()
                .position(|(mock, of)| *mock == at && *of == effect);
            let id = id.unwrap_or_else(|| {
                self.used_mocks.push((at, effect.clone()));
                self.used_mocks.len() - 1
            });
            used.push((
                at,
                UsedMock {
                    id,
                    of: self.declared[&effect].clone(),
                    effect,
                    is_mut,
                },
            ));
        }
        Ok(used.into_iter().map(|(_, used)| used).collect())
    }

    /// Every module hands on the mocks in it and below it: only there their types have a name.
    fn mocks_at_end(&mut self) {
        let mut own: BTreeMap<String, String> = BTreeMap::from([(String::new(), String::new())]);
        for (id, (at, effect)) in self.used_mocks.iter().enumerate() {
            let Mock {
                module, ty, cfg, ..
            } = &self.mocks[*at];
            let of = &self.declared[effect];
            own.entry(module.clone()).or_default().push_str(&format!(
                "    {cfg}all.push(crate::__rsfx_mocked::<dyn {of}>({id}, crate::__rsfx_arg::<{ty}>(\"{effect}\", \"{ty}\"), |tree| <{ty} as crate::__RsfxGen>::build(tree).map(|one| Box::new(one) as Box<dyn {of}>)));\n"
            ));
        }
        // Down to them from the root.
        let mut below: BTreeSet<String> = BTreeSet::new();
        for module in own.keys() {
            let mut at = module.as_str();
            while !at.is_empty() {
                below.insert(at.to_string());
                at = at.rsplit_once("::").map_or("", |(above, _)| above);
            }
        }
        for module in &below {
            let (above, name) = module.rsplit_once("::").unwrap_or(("", module));
            let cfg = &self.modules[module];
            own.entry(above.to_string())
                .or_default()
                .push_str(&format!("    {cfg}{name}::__rsfx_mocks(all);\n"));
        }
        for (module, calls) in own {
            self.at_end.entry(module).or_default().push_str(&format!(
                "\npub(crate) fn __rsfx_mocks(all: &mut Vec<crate::__RsfxMock>) {{\n{calls}}}\n"
            ));
        }
    }

    /// Whether the module has something to run, in it or below it.
    fn module(&mut self, program: &Program, module: &str) -> Result<bool> {
        let mut end = String::new();
        let mut calls = String::new();
        for item in &program.items {
            match item {
                Item::EffectTrait(decl) => {
                    end.push_str(mock_of(decl).map_or("", BuiltInMock::handler));
                }
                Item::Function(func) => {
                    let placed = Placed::function(func, module);
                    if let Some((runner, name, kind)) =
                        self.property(&placed, None, program, &mut end)?
                    {
                        let cfg = cfg::text_in(&func.attr_text());
                        calls.push_str(&format!(
                            "    {cfg}run.push(({name:?}, {}, {runner}));\n",
                            kind.prelude_expr()
                        ));
                    }
                }
                Item::ImplBlock(block) => {
                    let header = syn::parse_str::<syn::ItemImpl>(&format!("{} {{}}", block.header));
                    // One that cannot be read is an error of rustc.
                    let Ok(header) = &header else { continue };
                    let within = Fitted::of_impl(&header.generics);
                    for placed in self.symbols.methods_of(block, module) {
                        let mut runners = String::new();
                        let made = self.property(&placed, Some(&within), program, &mut runners)?;
                        if let Some((runner, name, kind)) = made
                            && let Ok(within) = within.as_ref()
                        {
                            let ty = within.held(&header.self_ty).to_token_stream();
                            let of_block = cfg::text_of(&header.attrs);
                            let cfg =
                                format!("{of_block}{}", cfg::text_in(&placed.func.attr_text()));
                            end.push_str(&format!("\n{of_block}impl {ty} {{{runners}}}\n"));
                            calls.push_str(&format!(
                                "    {cfg}run.push(({name:?}, {}, <{ty}>::{runner}));\n",
                                kind.prelude_expr()
                            ));
                        }
                    }
                }
                Item::ModInline {
                    attrs,
                    name,
                    program,
                    ..
                } if self.module(program, &submodule(module, name))? => {
                    let cfg = cfg::text_in(attrs);
                    calls.push_str(&format!("    {cfg}{name}::__rsfx_tests(run);\n"));
                }
                _ => {}
            }
        }
        let any = !calls.is_empty();
        if any || module.is_empty() {
            end.push_str(&format!(
                "\npub(crate) fn __rsfx_tests(run: &mut Vec<(&'static str, crate::__RsfxKind, fn() -> Result<bool, String>)>) {{\n{calls}}}\n"
            ));
        }
        self.at_end.insert(module.to_string(), end);
        Ok(any)
    }

    /// The name of the runner of a property, its name, and its kind, if it is one that can be run.
    fn property(
        &mut self,
        placed: &Placed<'_>,
        within: Option<&Result<Fitted, String>>,
        program: &Program,
        out: &mut String,
    ) -> Result<Option<(String, String, PropertyKind)>> {
        let func = &*placed.func;
        let (cfg, is_asked) = match parse_property_attr(&func.attrs)? {
            Some(cfg) => (cfg, true),
            // What a function says of itself is tried unasked, where that can be done.
            None if func.is_tried() => (PropertyConfig::default(), false),
            None => return Ok(None),
        };
        let name = name_of(placed);
        if !self.asked.has(&name) {
            return Ok(None);
        }
        let words: Vec<&str> = func.visibility.split_whitespace().collect();
        let why = if placed.of_trait {
            Some("it is of an `impl Trait for ..`")
        } else if words.contains(&"async") {
            Some("it is `async`")
        } else if words.contains(&"unsafe") {
            Some("it is `unsafe`")
        } else {
            None
        };
        let of_block = within.cloned().unwrap_or_else(|| Ok(Fitted::default()));
        let fitted = of_block.and_then(|within| Ok(within.and(&fitted_of(func)?)));
        let (fitted, unfit) = match fitted {
            Ok(fitted) => (fitted, None),
            Err(why) => (Fitted::default(), Some(why)),
        };
        let args = args_of(func, &fitted);
        let why = why.or(args.is_none().then_some("its arguments cannot be read"));
        let args = args.unwrap_or_default();
        let why = why.map(str::to_string).or(unfit);
        let why = why.or_else(|| self.without_its_mock(func));
        let why = why.or_else(|| {
            if is_asked {
                None
            } else {
                self.not_unasked(func)
            }
        });
        let why = why.or_else(|| {
            for arg in &args {
                match self
                    .own
                    .needed(&arg.given.made, &placed.module, placed.owner.as_deref())
                {
                    Ok(needed) => self.needed.extend(needed),
                    Err(why) => return Some(why),
                }
            }
            None
        });
        let mocks = if why.is_none() {
            self.mocks_of(func)
        } else {
            Ok(Vec::new())
        };
        let (mocks, unmocked) = match mocks {
            Ok(mocks) => (mocks, None),
            Err(why) => (Vec::new(), Some(why)),
        };
        if let Some(why) = why.or(unmocked) {
            self.skipped.push((name, why));
            return Ok(None);
        }
        let runner = format!("__rsfx_pbt_{}_{}", self.properties.len(), func.name);
        let kind = classify_property(func, is_asked);
        let covers = func
            .contracts
            .iter()
            .filter(|one| one.kind == ContractKind::Covers)
            .enumerate()
            .map(|(index, one)| (cover_id(placed, index), one));
        let property = Property {
            func,
            covers: covers.collect(),
            args,
            fitted: fitted.clone(),
            mocks,
            sites: self.sites.get(&func.body).map_or(&[], Vec::as_slice),
            name: &name,
            call: {
                let own = checking_name(func, CoversIn::Counted);
                let own = format!("{own}{}", fitted.given);
                if within.is_some() {
                    format!("Self::{own}")
                } else {
                    own
                }
            },
            is_asked,
            kind,
            runner: &runner,
            cases: self.asked.cases.unwrap_or(cfg.cases),
            seed: self.asked.seed.unwrap_or(cfg.seed),
        };
        out.push('\n');
        out.push_str(&cfg::text_in(&func.attr_text()));
        emit_property_runner(&property, program, self.symbols, &self.mocked, out)?;
        self.properties.push(name.clone());
        Ok(Some((runner, name, kind)))
    }

    /// Whether there is something to handle an effect with: a built-in mock, or a marked type.
    fn has_mock(&self, effect: &Effect) -> bool {
        let built_in = self.mocked.get(effect).copied().flatten();
        built_in.is_some() || self.mock_for(effect).is_some()
    }

    /// Why a function is not tried whose mock is there in another way.
    fn without_its_mock(&self, func: &FnDecl) -> Option<String> {
        let is_left_out = |effect: &&Effect| {
            let mocks = self.left_out.mocks.iter().flatten();
            !self.has_mock(effect) && mocks.into_iter().any(|of| self.symbols.covers(of, effect))
        };
        let effect = func.effects.iter().find(is_left_out);
        effect.map(|_| "the `cfg` of its mock leaves it out".to_string())
    }

    /// Why a function that nobody asked to be tested is not: it would reach outside.
    fn not_unasked(&self, func: &FnDecl) -> Option<String> {
        let effect = func.effects.iter().find(|effect| !self.has_mock(effect))?;
        let mark = match self.declared.contains_key(effect) {
            true => format!(" (`#[mock({effect})]` marks a type as one)"),
            false => String::new(),
        };
        let effect = self.symbols.shown(effect, &Open::new());
        Some(format!(
            "it has the effect `{effect}`, for which there is no mock{mark}"
        ))
    }
}

/// What stands for the parameters of a function.
fn fitted_of(func: &FnDecl) -> Result<Fitted, String> {
    let head = syn::parse_str::<syn::ItemFn>(&head_of(func));
    // One that cannot be read is an error of rustc.
    head.map_or_else(
        |_| Ok(Fitted::default()),
        |head| Fitted::of(&head.sig.generics),
    )
}

/// An argument of what is tried.
struct Arg {
    /// As it is taken: a name, or what takes it apart.
    pattern: String,
    given: Given,
}

/// The arguments, `self` as one by the name `__rsfx_self`.
fn args_of(func: &FnDecl, fitted: &Fitted) -> Option<Vec<Arg>> {
    let head = syn::parse_str::<syn::ItemFn>(&format!("fn f{}{} {{}}", func.generics, func.params));
    let inputs = head.ok()?.sig.inputs;
    let args = inputs.into_iter().map(|input| match input {
        syn::FnArg::Receiver(this) => Arg {
            pattern: "__rsfx_self".to_string(),
            given: Given::of(&fitted.taken(&this.ty)),
        },
        syn::FnArg::Typed(input) => Arg {
            pattern: input.pat.to_token_stream().to_string(),
            given: Given::of(&fitted.taken(&input.ty)),
        },
    });
    Some(args.collect())
}

struct Property<'a> {
    func: &'a FnDecl,
    /// What it `covers`, each with its name in the runner.
    covers: Vec<(String, &'a Contract)>,
    args: Vec<Arg>,
    fitted: Fitted,
    mocks: Vec<UsedMock>,
    /// The places in it that are marked.
    sites: &'a [Site],
    /// With its module and its type.
    name: &'a str,
    call: String,
    /// Whether it is a `#[property]`.
    is_asked: bool,
    kind: PropertyKind,
    runner: &'a str,
    cases: usize,
    seed: u64,
}

fn emit_property_runner(
    property: &Property<'_>,
    program: &Program,
    symbols: &Symbols,
    mocked: &BTreeMap<Effect, Option<BuiltInMock>>,
    out: &mut String,
) -> Result<()> {
    let &Property {
        func,
        ref covers,
        ref args,
        ref fitted,
        ref mocks,
        sites,
        name,
        ref call,
        is_asked,
        kind,
        runner,
        cases,
        seed: base_seed,
    } = property;
    let requires: Vec<&str> = func
        .contracts
        .iter()
        .filter(|c| c.kind == ContractKind::Requires)
        .map(|c| c.expr.as_str())
        .collect();
    // A `bool` says whether the property holds; of any other function it is what it gives.
    let verdict = verdict_of(func, is_asked);
    let may_say_nothing = verdict == Some(Verdict::OptionBool);
    let returns_bool = verdict == Some(Verdict::Bool);

    // Capabilities required by this property function that match declared effect traits.
    let mut cap_setup = String::new();
    let mut cap_args = Vec::new();
    for (effect, is_mut) in symbols.capabilities(&func.effects, &Open::new()) {
        let borrow = if is_mut { "&mut" } else { "&" };
        if let Some(mock) = mocks.iter().find(|mock| mock.effect == effect) {
            cap_args.push(format!("{borrow} *__rsfx_mock_{}", mock.id));
            continue;
        }
        match mocked.get(&effect).copied().flatten() {
            Some(BuiltInMock::Clock) => {
                cap_setup.push_str("        let mut __sim_clock = __RsfxSimClock(case_rng.next_u64() % 10_000_000);\n");
                cap_args.push(format!("{borrow} __sim_clock"));
            }
            Some(BuiltInMock::Draw) => {
                cap_setup.push_str("        let mut __sim_draw = __RsfxSimDraw(__RsfxRng::new(case_seed ^ 0x9E37_79B9_7F4A_7C15));\n");
                cap_args.push(format!("{borrow} __sim_draw"));
            }
            None => bail!(
                "property `{name}` requires effect `{effect}`, which has no mock: mark a type that handles it with `#[mock({effect})]` (built in are a `Clock` with `fn now(&self) -> u64` alone and a `Draw` with `fn next_u64(&mut self) -> u64` alone)"
            ),
        }
    }

    let given = args
        .iter()
        .enumerate()
        .map(|(at, arg)| arg.given.hand(&format!("__rsfx_{at}")));
    let call_args = given.chain(cap_args).collect::<Vec<_>>().join(", ");
    let all_requires: Vec<String> = requires
        .iter()
        .map(|one| format!("({})", renamed(&fitted.expr(one), "self", "__rsfx_self")))
        .collect();
    let req_cond = if requires.is_empty() {
        "true".to_string()
    } else {
        all_requires.join(" && ")
    };

    // What it `ensures` it checks itself.
    let ensures_code = match (returns_bool, may_say_nothing) {
        (true, _) => "            assert!(result, \"property returned false\");\n",
        (_, true) => {
            "            let Some(result) = result else { return None; };\n            assert!(result, \"property returned false\");\n"
        }
        _ => "",
    };
    // Whether it did what it is there for, or refused.
    let outcome = match returns_bool || may_say_nothing {
        true => None,
        false => func
            .return_type
            .as_deref()
            .and_then(|ty| ty.split('<').next())
            .and_then(|ty| ty.rsplit("::").next()),
    };
    let ensures_code = match outcome.map(str::trim) {
        Some("Result") => "            crate::__rsfx_outcome(result.is_ok(), \"Err\");\n",
        Some("Option") => "            crate::__rsfx_outcome(result.is_some(), \"None\");\n",
        _ => ensures_code,
    };
    let sites: String = sites
        .iter()
        .map(|site| format!("({:?}, {}, {:?}), ", site.id, site.line, site.after))
        .collect();
    let covers: String = covers
        .iter()
        .map(|(id, one)| {
            let (expr, line) = (&one.expr, one.span.line);
            let clause = format!("{} {expr}", one.kind.word());
            format!("crate::__RsfxCover {{ id: {id:?}, clause: {clause:?}, expr: {expr:?}, line: {line} }}, ")
        })
        .collect();
    let types: Vec<String> = args
        .iter()
        .map(|arg| arg.given.made.to_token_stream().to_string())
        .collect();
    let descriptions: String = args
        .iter()
        .zip(&types)
        .map(|(arg, ty)| {
            let shown = arg.pattern.replace("__rsfx_self", "self");
            let shown = shown.strip_prefix("mut ").unwrap_or(&shown);
            format!("crate::__rsfx_arg::<{ty}>({shown:?}, {ty:?}), ")
        })
        .collect();
    let build = |refused: &str| -> String {
        let one = |(at, ty): (usize, &String)| {
            format!(
                "let Some(mut __rsfx_{at}) = <{ty} as crate::__RsfxGen>::build(&__rsfx_made[{at}]) else {{ return {refused}; }}; "
            )
        };
        let mocked = |(at, mock): (usize, &UsedMock)| {
            let (id, of) = (mock.id, &mock.of);
            let at = types.len() + at;
            format!(
                "let Some(mut __rsfx_mock_{id}) = crate::__rsfx_mock_value::<dyn {of}>({id}, &__rsfx_made[{at}]) else {{ return {refused}; }}; "
            )
        };
        let args: String = types.iter().enumerate().map(one).collect();
        args + &mocks.iter().enumerate().map(mocked).collect::<String>()
    };
    let ids: Vec<usize> = mocks.iter().map(|mock| mock.id).collect();
    let mocked: String = ids
        .iter()
        .map(|id| format!("crate::__rsfx_mock({id}).expect(\"a mock\").arg, "))
        .collect();
    let (made_to_ask, made_to_try) = (build("false"), build("Some(true)"));
    let named: String = args
        .iter()
        .enumerate()
        .map(|(at, arg)| arg.given.bind(&arg.pattern, &format!("__rsfx_{at}")))
        .collect();
    let (ints, floats) = numbers_of(func, program);
    let requires = requires
        .iter()
        .map(|r| format!("`{r}`"))
        .collect::<Vec<_>>()
        .join(", ");
    let kind_expr = kind.prelude_expr();
    // A condition that ends in a panic (a sum that does not fit) is not met.
    out.push_str(&format!(
        r#"pub(crate) fn {runner}() -> Result<bool, String> {{
    use crate::{{__RsfxRng, __RsfxSimClock, __RsfxSimDraw}};
    let __rsfx_ids: &[usize] = &{ids:?};
    if __rsfx_ids.iter().any(|id| crate::__rsfx_mock(*id).is_none()) {{ return Err("the `cfg` of its mock leaves it out".to_string()); }}
    let __rsfx_meets = |__rsfx_made: &[crate::__RsfxTree]| -> bool {{
        crate::__rsfx_caught(|| -> bool {{ {made_to_ask}{named}{req_cond} }}).unwrap_or(false)
    }};
    let __rsfx_holds = |__rsfx_case: u64, __rsfx_made: &[crate::__RsfxTree]| -> Option<bool> {{
        let mut case_rng = __RsfxRng::new(__rsfx_case);
        let case_seed = __rsfx_case;
{cap_setup}        crate::__rsfx_caught(move || -> Option<bool> {{
            {made_to_try}let result = {call}({call_args});
{ensures_code}            let _ = result;
            Some(true)
        }}).unwrap_or(Some(false))
    }};
    crate::__rsfx_try(&crate::__RsfxAsk {{
        name: {name:?},
        cases: {cases},
        seed: {base_seed},
        ints: &{ints:?},
        floats: &{floats:?},
        requires: {requires:?},
        is_asked: {is_asked},
        kind: {kind_expr},
        args: &[{descriptions}{mocked}],
        sites: &[{sites}],
        covers: &[{covers}],
        meets: &__rsfx_meets,
        holds: &__rsfx_holds,
    }})
}}
"#
    ));
    Ok(())
}

/// The numbers that stand in the property and in the constants of its file: what it does may
/// change at one of them.
fn numbers_of(func: &FnDecl, program: &Program) -> (Vec<i128>, Vec<f64>) {
    fn collect(tokens: TokenStream, ints: &mut BTreeSet<i128>, floats: &mut Vec<f64>) {
        for token in tokens {
            match token {
                TokenTree::Group(group) => collect(group.stream(), ints, floats),
                TokenTree::Literal(literal) => match syn::Lit::new(literal) {
                    syn::Lit::Int(int) => ints.extend(int.base10_parse::<u64>().map(i128::from)),
                    syn::Lit::Float(float) => {
                        floats.extend(float.base10_parse::<f64>().ok().filter(|f| f.is_finite()));
                    }
                    _ => {}
                },
                _ => {}
            }
        }
    }
    let constants = program.items.iter().filter_map(|item| match item {
        Item::RawRust { text, .. } => Some(text.as_str()),
        _ => None,
    });
    let constants = constants.filter(|text| {
        syn::parse_file(text).is_ok_and(|file| {
            file.items
                .iter()
                .all(|item| matches!(item, syn::Item::Const(_) | syn::Item::Static(_)))
        })
    });
    let texts = func.contracts.iter().map(|contract| contract.expr.as_str());
    let texts = texts.chain([func.body.as_str()]).chain(constants);
    let (mut ints, mut floats) = (BTreeSet::new(), Vec::new());
    for tokens in texts.filter_map(|text| text.parse().ok()) {
        collect(tokens, &mut ints, &mut floats);
    }
    floats.extend(ints.iter().map(|int| *int as f64));
    floats.sort_by(f64::total_cmp);
    floats.dedup();
    (ints.into_iter().collect(), floats)
}

/// What the `#[property]` among the attributes asks for, if there is one.
fn parse_property_attr(attrs: &[Attr]) -> Result<Option<PropertyConfig>> {
    for attr in attrs.iter().filter(|attr| attr.is_property()) {
        let trimmed = attr.text.trim();
        if trimmed == "#[property]" {
            return Ok(Some(PropertyConfig::default()));
        }
        if let Some(inner) = trimmed
            .strip_prefix("#[property(")
            .and_then(|s| s.strip_suffix(")]"))
        {
            let mut cfg = PropertyConfig::default();
            for part in inner.split(',') {
                let p = part.trim();
                if p.is_empty() {
                    continue;
                }
                let Some((k, v)) = p.split_once('=') else {
                    bail!("invalid `#[property(...)]` option `{p}`");
                };
                match k.trim() {
                    "cases" => cfg.cases = v.trim().parse()?,
                    "seed" => cfg.seed = v.trim().parse()?,
                    other => bail!("unknown `#[property(...)]` option `{other}`"),
                }
            }
            return Ok(Some(cfg));
        }
    }
    Ok(None)
}

const PBT_RUNTIME_PRELUDE: &str = include_str!("pbt_prelude.rs");

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::parser::parse_program;

    #[test]
    fn lowers_property_function_with_deterministic_runner_and_clock_mock() {
        let src = r#"
#[effect]
trait Clock {
    fn now(&self) -> u64;
}

#[property(cases = 50, seed = 7)]
fn monotonic(a: u64, b: u64) -> u64
    with { Clock }
    requires a <= 500
    ensures result >= a
{
    let _t = Clock::now();
    a + b
}
"#;
        let program = parse_program(src).unwrap();
        let lowered = lower_to_pbt(&program, &LeftOut::default(), &Asked::default()).unwrap();
        assert_eq!(lowered.properties, vec!["monotonic"]);
        assert!(lowered.code.contains("struct __RsfxSimClock"));
        assert!(
            lowered
                .code
                .contains("fn __rsfx_pbt_0_monotonic() -> Result<bool, String>")
        );
        assert!(lowered.code.contains("seed: 7,"));
    }
}
