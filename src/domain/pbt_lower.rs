//! The program of `rsfx test`: it generates inputs, the same on every run, for every `#[property]`
//! and for every function with an `ensures` or a `covers` contract, and calls the function with
//! them.
//!
//! # What a function `covers`
//!
//! A `covers` is evaluated in the function itself, after its `ensures` and with the same names:
//! `result`, and the arguments as an `ensures` sees them (a by-value argument has to be `Clone`).
//! At least one case has to meet each `covers`:
//!
//! ```text
//! a case that passes     counted once for each `covers` that it met
//! no case that passes    NOT TESTED, a failure, also without `#[property]`
//! a `covers` met by none UNCOVERED, a failure
//! all met                PASS or SMOKE as without `covers`, and how many cases met each
//! ```
//!
//! - These are not counted: inputs that do not satisfy the `requires`, inputs that a `#[property]`
//!   discards (`None`), and the runs made while shrinking a counterexample.
//! - A case does not meet an expression that panics; the output shows the number of such cases.
//! - A call from another function, or a recursive call, counts, too. For a `const fn`, only the
//!   calls of the test count: the function that evaluates its `covers` is separate from it.
//! - The inputs are the same on every run. A condition that is rarely met needs more of them:
//!   `#[property(cases = N)]` or `--cases`.
//! - A function that cannot be tested is `SKIPPED`, as without `covers`.
//!
//! # Names in the generated code
//!
//! The runtime is a module of its own, `crate::__rsfx`, where no name of the program is in scope.
//! The code that rsfx writes into a module of the program shares its scope, so a module that
//! declares an `Option` or a `Result` must not change what that code means. It names items only
//! by a path that starts with `::core`, `::std` or `crate::__rsfx`, and its variables start with
//! `__rsfx_`. One name is an exception: `result`, which a contract uses for the return value. The
//! same holds for the checks that [`lower`](crate::domain::lower) writes; these use `::core`, which
//! a `#![no_std]` program has, too. A `macro_rules!` of the program is in scope in a later module,
//! so the runtime calls the macros of the standard library by path.
//!
//! # What `rsfx mutate` adds
//!
//! [`RunnerOptions`] add a time limit, the inputs of another run, and a report of the functions that
//! were called. Without them, the generated code is that of `rsfx test`. The runner prints a line
//! that starts with [`ENTERED`] or [`TIMED_OUT`]; [`entered_functions`] and [`has_timed_out`] read
//! them, as [`failed_tests`] reads the lines that start with [`FAILED`].

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::num::ParseIntError;
use std::time::Duration;

use proc_macro2::{TokenStream, TokenTree};
use quote::ToTokens;

use crate::domain::ast::{
    Attr, Contract, ContractKind, Effect, EffectTraitDecl, FnDecl, Item, Program,
};
use crate::domain::cfg::{self, KnownCfg};
use crate::domain::changes::Changes;
use crate::domain::contract_check::{
    ContractSubstance, Verdict, body_has_assertion, classify_contract,
};
use crate::domain::fitted::Instantiation;
use crate::domain::lower::{CoversIn, LoweredRust, checking_name, cover_id, lower_with, renamed};
use crate::domain::macros::Configured;
use crate::domain::own_types::{OwnTypes, ParamGen};
use crate::domain::reach::{MarkedFunctions, PANICKED_IN, Site, Sites, mark_functions, marked};
use crate::domain::symbols::{Open, Placed, Symbols, function_name, head_of, submodule};
use crate::domain::type_decls::{Head, TypeScope};
use crate::domain::word::{Word, text_key};

/// Whether a PBT target verifies a substantive property or only checks for absence of panics.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PropertyKind {
    Verified,
    Smoke,
}

impl PropertyKind {
    fn prelude_expr(self) -> &'static str {
        match self {
            Self::Verified => "crate::__rsfx::__RsfxKind::Verified",
            Self::Smoke => "crate::__rsfx::__RsfxKind::Smoke",
        }
    }
}

/// Classify whether a PBT target verifies a substantive property or is a no-panic smoke check.
/// `verdict` is how its return value says whether it holds, if it does.
pub fn classify_property(
    func: &FnDecl,
    is_property: bool,
    verdict: Option<Verdict>,
) -> PropertyKind {
    let has_substantive_ensures = func.contracts.iter().any(|c| {
        c.kind == ContractKind::Ensures
            && matches!(classify_contract(func, c), ContractSubstance::Substantive)
    });
    if has_substantive_ensures {
        return PropertyKind::Verified;
    }
    if is_property && (verdict.is_some() || body_has_assertion(func)) {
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
    /// The lowered program inside `code`, with its line numbers in `code`.
    pub base: LoweredRust,
    pub properties: Vec<String>,
    /// The numeric literals from which the inputs of each property are generated.
    pub literals: LiteralsByName,
}

/// The literals of the properties by name. Methods of several `impl` blocks may have the same name:
/// they are in the order of the program.
pub type LiteralsByName = BTreeMap<String, Vec<Literals>>;

/// What `rsfx mutate` adds to the runner.
#[derive(Debug, Default)]
pub struct RunnerOptions<'a> {
    /// The runner ends its process after this time.
    pub time_limit: Option<Duration>,
    /// Literals to generate inputs from, in addition to those of the program: a mutant may have lost
    /// the literal that leads to the input that detects it.
    pub literals: Option<&'a LiteralsByName>,
    /// The functions whose calls the runner reports.
    pub marked: Option<MarkedFunctions<'a>>,
}

/// Why no test runner can be generated: the cause is in the program or in the [`TestOptions`], not
/// in the environment.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LoweringError(String);

impl fmt::Display for LoweringError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for LoweringError {}

impl From<ParseIntError> for LoweringError {
    fn from(error: ParseIntError) -> Self {
        Self(error.to_string())
    }
}

/// Starts the line with the name of a property that failed.
pub const FAILED: &str = "FAIL ";
/// Stands for [`FAILED`] in the source of the runtime.
const FAILED_PLACEHOLDER: &str = "__RSFX_FAILED ";
/// Starts the line with the numbers of the functions that were called.
pub const ENTERED: &str = "__RSFX_ENTERED ";
/// The line that a runner prints when it has reached its time limit.
pub const TIMED_OUT: &str = "__RSFX_TIMED_OUT";

/// Returns the functions that a runner reports as called, by their numbers. `None`: it reports
/// nothing, because it did not run to its end.
pub fn entered_functions(stdout: &str) -> Option<BTreeSet<usize>> {
    let line = stdout
        .lines()
        .rev()
        .find_map(|line| line.strip_prefix(ENTERED))?;
    line.split_whitespace()
        .map(|number| number.parse().ok())
        .collect()
}

pub fn has_timed_out(stderr: &str) -> bool {
    stderr.lines().any(|line| line == TIMED_OUT)
}

/// Returns the properties that a runner reports as failed.
pub fn failed_tests(stderr: &str, properties: &[String]) -> Vec<String> {
    let failed = stderr.lines().filter_map(|line| line.strip_prefix(FAILED));
    let failed = failed.filter(|name| properties.iter().any(|property| property == name));
    failed.map(str::to_string).collect()
}

/// The options of a test run.
#[derive(Debug, Clone, Default)]
pub struct TestOptions {
    pub cases: Option<usize>,
    pub seed: Option<u64>,
    /// Test only the functions whose name contains this.
    pub only: Option<String>,
}

impl TestOptions {
    /// Whether the name is selected.
    fn selects(&self, name: &str) -> bool {
        let only = self.only.as_deref();
        only.is_none_or(|only| name.contains(only))
    }
}

/// The properties and mocks that exist only under other `#[cfg(..)]` configurations.
#[derive(Debug, Default)]
pub struct LeftOut {
    /// The names of the properties.
    names: Vec<String>,
    /// The effects of each mock.
    mocks: Vec<Vec<Effect>>,
}

impl LeftOut {
    /// The properties and mocks of `whole` that are not in `there`, which is the program in the
    /// configuration `cfg`.
    pub fn of(whole: &Program, there: &Program, cfg: Option<&KnownCfg>) -> Self {
        let [mut all, there] = [(whole, None), (there, cfg)].map(|(program, cfg)| {
            let symbols = Symbols::of(&Configured::of(program, cfg));
            let mut all = Self::default();
            all.collect(program, "", &symbols);
            all
        });
        let there_names: BTreeSet<String> = there.names.iter().map(|name| text_key(name)).collect();
        all.names
            .retain(|name| !there_names.contains(&text_key(name)));
        all.mocks.retain(|mock| !there.mocks.contains(mock));
        all
    }

    fn collect(&mut self, program: &Program, module: &str, symbols: &Symbols) {
        for mock in &program.mocks {
            let effects = mock.of.effects().iter();
            let effects = effects.filter_map(|name| symbols.effects.get(name));
            self.mocks.push(effects.cloned().collect());
        }
        let is_tested =
            |func: &FnDecl| func.is_tested() || func.attrs.iter().any(Attr::is_property);
        for item in &program.items {
            let placed = match item {
                Item::Function(func) => vec![Placed::function(func, module)],
                Item::ImplBlock(block) => symbols.methods_of(block, module),
                Item::ModInline { name, program, .. } => {
                    self.collect(program, &submodule(module, name.key()), symbols);
                    continue;
                }
                _ => continue,
            };
            let tried = placed.iter().filter(|placed| is_tested(&placed.func));
            self.names.extend(tried.map(name_of));
        }
    }
}

/// The name of a property, as used in output.
fn name_of(placed: &Placed<'_>) -> String {
    function_name(&placed.module, placed.owner.as_ref(), &placed.func.name)
}

/// Lower an `.rsfx` program into a deterministic PBT runner binary with SplitMix64 PRNG,
/// `requires` filtering, shrinking, and automatic `Clock`/`Draw` mocks. `program` is the
/// configuration `cfg` that the runner is compiled for; `left_out` holds the properties and
/// mocks that only other configurations have.
pub fn lower_to_pbt(
    program: &Program,
    cfg: Option<&KnownCfg>,
    left_out: &LeftOut,
    asked: &TestOptions,
    runner: &RunnerOptions<'_>,
) -> Result<LoweredPbt, LoweringError> {
    let with_marks = runner
        .marked
        .as_ref()
        .map(|functions| mark_functions(program, functions));
    let (program, sites) = &marked(with_marks.as_ref().unwrap_or(program));
    let configured = Configured::of(program, cfg);
    let symbols = Symbols::of(&configured);
    let changes = Changes::of(program, &symbols);
    let mut walk = Walk {
        sites,
        left_out,
        symbols: &symbols,
        own: OwnTypes::of(&configured, &symbols),
        needed: BTreeSet::new(),
        asked,
        more_literals: runner.literals,
        mocked: BTreeMap::new(),
        properties: Vec::new(),
        literals: LiteralsByName::new(),
        skipped: Vec::new(),
        at_end: BTreeMap::new(),
        mocks: Vec::new(),
        declared: BTreeMap::new(),
        used_mocks: Vec::new(),
        modules: BTreeMap::new(),
    };
    walk.collect_mocks(program, "", "");
    walk.module(program, "")?;
    // The runner reports them as skipped.
    let names = left_out.names.iter().filter(|name| asked.selects(name));
    walk.properties.extend(names.cloned());
    if let Some(only) = &asked.only
        && walk.properties.is_empty()
        && walk.skipped.is_empty()
    {
        return Err(LoweringError(format!(
            "no property to test has `{only}` in its name"
        )));
    }
    walk.mocks_at_end();
    let Walk {
        properties,
        literals,
        skipped,
        mut at_end,
        own,
        needed,
        ..
    } = walk;
    for (module, impls) in own.generator_impls(needed) {
        at_end.entry(module).or_default().push_str(&impls);
    }
    let skipped: String = skipped
        .iter()
        .map(|(name, why)| format!("({name:?}, {why:?}), "))
        .collect();

    let base = lower_with(program, &symbols, &changes, CoversIn::Counted, &at_end);
    // Rename any user `fn main(` so the PBT runner provides the executable entry point.
    let base_renamed = base.code.replace("fn main(", "fn __rsfx_user_main(");

    let mut out = String::new();
    out.push_str("#![allow(dead_code, unused_variables, unused_imports, unused_mut, unused_parens, private_interfaces)]\n");
    out.push_str(&base_renamed);
    out.push_str("\n// --- rsfx deterministic PBT harness ---\n");
    let mut runtime = PBT_RUNTIME_PRELUDE.replace(FAILED_PLACEHOLDER, FAILED);
    let (mut limit, mut mocks, mut report) = (String::new(), "__rsfx_mocks", ["", ""]);
    if runner.time_limit.is_some() || runner.marked.is_some() {
        runtime.push_str(PBT_MUTATION_PRELUDE);
        for (name, text) in [
            ("__RSFX_ENTERED", ENTERED),
            ("__RSFX_TIMED_OUT", TIMED_OUT),
            ("__RSFX_PANICKED_IN", PANICKED_IN),
        ] {
            runtime.push_str(&format!("const {name}: &str = {text:?};\n"));
        }
    }
    if let Some(time) = runner.time_limit {
        let millis = u64::try_from(time.as_millis()).unwrap_or(u64::MAX);
        limit = format!(
            "    crate::__rsfx::__rsfx_limit_time({millis}, || ::std::process::exit(1));\n"
        );
    }
    if runner.marked.is_some() {
        // The runner calls it after it has set its panic hook.
        mocks = "|__rsfx_all| { crate::__rsfx::__rsfx_watch_panics(); __rsfx_mocks(__rsfx_all) }";
        report = ["crate::__rsfx::__rsfx_report_entered(", ")"];
    }
    let [report, reported] = report;
    out.push_str(&format!("mod __rsfx {{\n{runtime}}}\n"));
    out.push_str(&format!(
        "\nfn main() {{\n{limit}    if !{report}crate::__rsfx::__rsfx_main(&{properties:?}, &[{skipped}], {mocks}, __rsfx_tests){reported} {{\n        ::std::process::exit(1);\n    }}\n}}\n"
    ));

    Ok(LoweredPbt {
        code: out,
        // One line precedes it.
        base: base.shifted_by(1),
        properties,
        literals,
    })
}

/// A built-in mock of `rsfx test`: a `Clock` or a `Draw` with its one method.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BuiltInMock {
    Clock,
    Draw,
}

impl BuiltInMock {
    /// Its `impl`, placed next to the trait.
    fn handler(self) -> &'static str {
        match self {
            Self::Clock => {
                "\nimpl Clock for crate::__rsfx::__RsfxSimClock {\n    fn now(&self) -> ::core::primitive::u64 { self.0 }\n}\n"
            }
            Self::Draw => {
                "\nimpl Draw for crate::__rsfx::__RsfxSimDraw {\n    fn next_u64(&mut self) -> ::core::primitive::u64 { self.0.next_u64() }\n}\n"
            }
        }
    }
}

/// The built-in mock that can handle an effect trait of the module `scope`.
fn mock_of(decl: &EffectTraitDecl, scope: &TypeScope<'_>) -> Option<BuiltInMock> {
    let [method] = decl.methods.as_slice() else {
        return None;
    };
    let read = syn::parse_str::<syn::ItemTrait>(&decl.raw_trait).ok()?;
    // The mock implements nothing else: no associated type or constant, generics, or supertrait.
    let alone = read.items.len() == 1
        && read.generics.params.is_empty()
        && read.supertraits.iter().all(|bound| match bound {
            syn::TypeParamBound::Trait(bound) => {
                let name = bound.path.segments.last().map(|last| Word::of(&last.ident));
                matches!(name.as_ref().map(Word::key), Some("Send" | "Sync"))
            }
            _ => true,
        });
    let fits = match read.items.first() {
        Some(syn::TraitItem::Fn(method)) => {
            let returns_u64 = match &method.sig.output {
                syn::ReturnType::Type(_, ty) => matches!(scope.head(ty), Head::Primitive("u64")),
                syn::ReturnType::Default => false,
            };
            method.sig.inputs.len() == 1 && method.sig.asyncness.is_none() && returns_u64
        }
        _ => false,
    };
    if !alone || !fits || !method.effects.is_empty() {
        return None;
    }
    match (decl.name.key(), method.name.key(), method.takes_mut) {
        ("Clock", "now", false) => Some(BuiltInMock::Clock),
        ("Draw", "next_u64", true) => Some(BuiltInMock::Draw),
        _ => None,
    }
}

/// Traverses the modules of a program and collects its properties.
struct Walk<'a> {
    sites: &'a Sites,
    left_out: &'a LeftOut,
    symbols: &'a Symbols,
    own: OwnTypes<'a>,
    /// The types of the program that have to be generated.
    needed: BTreeSet<(String, Word)>,
    asked: &'a TestOptions,
    /// See [`RunnerOptions::literals`].
    more_literals: Option<&'a LiteralsByName>,
    /// The built-in mock of each effect trait of the program.
    mocked: BTreeMap<Effect, Option<BuiltInMock>>,
    properties: Vec<String>,
    /// Those in the program.
    literals: LiteralsByName,
    /// The properties that cannot be run, and why.
    skipped: Vec<(String, String)>,
    /// The code appended to each module: a runner there has the same scope as the property.
    at_end: BTreeMap<String, String>,
    mocks: Vec<Mock>,
    /// Where each effect trait is declared: `crate::ports::Store`.
    declared: BTreeMap<Effect, String>,
    /// The mocks that are used as a handler, each with its effect; the index is the id.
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

/// A mock used as the handler of one capability.
struct UsedMock {
    id: usize,
    effect: Effect,
    is_mut: bool,
    /// The absolute path of the trait.
    of: String,
}

impl Walk<'_> {
    fn collect_mocks(&mut self, program: &Program, module: &str, cfg: &str) {
        self.modules.insert(module.to_string(), cfg.to_string());
        for mock in &program.mocks {
            self.mocks.push(Mock {
                module: module.to_string(),
                ty: mock.ty.written().to_string(),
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
                    let path = submodule(module, decl.name.key());
                    self.declared
                        .insert(decl.effect.clone(), format!("crate::{path}"));
                    let fits = mock_of(decl, &self.own.scope(module));
                    let known = self.mocked.entry(decl.effect.clone()).or_insert(fits);
                    // If a trait is declared more than once, every declaration has to match.
                    *known = known.and(fits);
                }
                Item::ModInline {
                    attrs,
                    name,
                    program,
                    ..
                } => {
                    self.collect_mocks(
                        program,
                        &submodule(module, name.key()),
                        &cfg::text_in(attrs),
                    );
                }
                _ => {}
            }
        }
    }

    /// The `#[mock]` type that handles an effect: that effect, or one that covers it.
    fn mock_for(&self, effect: &Effect) -> Option<usize> {
        let handles = |mock: &Mock| {
            mock.effects
                .iter()
                .any(|of| self.symbols.covers(of, effect))
        };
        self.declared.get(effect)?;
        self.mocks.iter().position(handles)
    }

    /// The mocks used as the handlers of a function; `Err` with why they cannot be used.
    fn mocks_of(&mut self, func: &FnDecl) -> Result<Vec<UsedMock>, String> {
        let mut used: Vec<(usize, UsedMock)> = Vec::new();
        for (effect, is_mut) in self.symbols.capabilities(&func.effects, &Open::new()) {
            let Some(at) = self.mock_for(&effect) else {
                continue;
            };
            let mock = &self.mocks[at];
            // Each handler is a separate value: the state of one is not visible to the other.
            if let Some((_, other)) = used
                .iter()
                .find(|(other, one)| *other == at && (one.is_mut || is_mut))
            {
                return Err(format!(
                    "its mock `{}` handles both `{}` and `{effect}`, and each would get a separate value of it",
                    mock.ty, other.effect
                ));
            }
            let ty: syn::Type = syn::parse_str(&mock.ty).map_err(|error| error.to_string())?;
            let needed = self.own.needed(&ty, &mock.module, None);
            self.needed
                .extend(needed.map_err(|why| format!("for its mock, {why}"))?);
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

    /// Every module registers the mocks in it and in its submodules: their types can be named there.
    fn mocks_at_end(&mut self) {
        let mut own: BTreeMap<String, String> = BTreeMap::from([(String::new(), String::new())]);
        for (id, (at, effect)) in self.used_mocks.iter().enumerate() {
            let Mock {
                module, ty, cfg, ..
            } = &self.mocks[*at];
            let of = &self.declared[effect];
            own.entry(module.clone()).or_default().push_str(&format!(
                "    {cfg}__rsfx_all.push(crate::__rsfx::__rsfx_mocked::<dyn {of}>({id}, crate::__rsfx::__rsfx_arg::<{ty}>(\"{effect}\"), |__rsfx_tree| <{ty} as crate::__rsfx::__RsfxGen>::build(__rsfx_tree).map(|__rsfx_one| ::std::boxed::Box::new(__rsfx_one) as ::std::boxed::Box<dyn {of}>)));\n"
            ));
        }
        // The modules on the path from the root to each of them.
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
                .push_str(&format!("    {cfg}{name}::__rsfx_mocks(__rsfx_all);\n"));
        }
        for (module, calls) in own {
            self.at_end.entry(module).or_default().push_str(&format!(
                "\npub(crate) fn __rsfx_mocks(__rsfx_all: &mut crate::__rsfx::__RsfxMocks) {{\n{calls}}}\n"
            ));
        }
    }

    /// Whether the module or a submodule has a property to run.
    fn module(&mut self, program: &Program, module: &str) -> Result<bool, LoweringError> {
        let mut end = String::new();
        let mut calls = String::new();
        for item in &program.items {
            match item {
                Item::EffectTrait(decl) => {
                    let mock = mock_of(decl, &self.own.scope(module));
                    end.push_str(mock.map_or("", BuiltInMock::handler));
                }
                Item::Function(func) => {
                    let placed = Placed::function(func, module);
                    if let Some((runner, name, kind)) =
                        self.property(&placed, None, program, &mut end)?
                    {
                        let cfg = cfg::text_in(&func.attr_text());
                        calls.push_str(&format!(
                            "    {cfg}__rsfx_run.push(({name:?}, {}, {runner}));\n",
                            kind.prelude_expr()
                        ));
                    }
                }
                Item::ImplBlock(block) => {
                    let header = syn::parse_str::<syn::ItemImpl>(&format!("{} {{}}", block.header));
                    // rustc reports a header that does not parse.
                    let Ok(header) = &header else { continue };
                    let within = Instantiation::of_impl(&header.generics);
                    for placed in self.symbols.methods_of(block, module) {
                        let mut runners = String::new();
                        let runner =
                            self.property(&placed, Some(&within), program, &mut runners)?;
                        if let Some((runner, name, kind)) = runner
                            && let Ok(within) = within.as_ref()
                        {
                            let ty = within.instantiate(&header.self_ty).to_token_stream();
                            let of_block = cfg::text_of(&header.attrs);
                            let cfg =
                                format!("{of_block}{}", cfg::text_in(&placed.func.attr_text()));
                            end.push_str(&format!("\n{of_block}impl {ty} {{{runners}}}\n"));
                            calls.push_str(&format!(
                                "    {cfg}__rsfx_run.push(({name:?}, {}, <{ty}>::{runner}));\n",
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
                } if self.module(program, &submodule(module, name.key()))? => {
                    let cfg = cfg::text_in(attrs);
                    calls.push_str(&format!(
                        "    {cfg}{}::__rsfx_tests(__rsfx_run);\n",
                        name.written()
                    ));
                }
                _ => {}
            }
        }
        let any = !calls.is_empty();
        if any || module.is_empty() {
            end.push_str(&format!(
                "\npub(crate) fn __rsfx_tests(__rsfx_run: &mut crate::__rsfx::__RsfxTests) {{\n{calls}}}\n"
            ));
        }
        self.at_end.insert(module.to_string(), end);
        Ok(any)
    }

    /// Returns the runner's name, the property's name, and its kind, if the property can be run.
    fn property(
        &mut self,
        placed: &Placed<'_>,
        within: Option<&Result<Instantiation, String>>,
        program: &Program,
        out: &mut String,
    ) -> Result<Option<(String, String, PropertyKind)>, LoweringError> {
        let func = &*placed.func;
        let (cfg, is_property) = match parse_property_attr(&func.attrs)? {
            Some(cfg) => (cfg, true),
            // A function with contracts is tested without `#[property]`, where possible.
            None if func.is_tested() => (PropertyConfig::default(), false),
            None => return Ok(None),
        };
        let name = name_of(placed);
        if !self.asked.selects(&name) {
            return Ok(None);
        }
        let why = if placed.of_trait {
            Some("it is in an `impl Trait for ..`")
        } else if func.qualifiers.is_async {
            Some("it is `async`")
        } else if func.qualifiers.is_unsafe {
            Some("it is `unsafe`")
        } else {
            None
        };
        let of_block = within
            .cloned()
            .unwrap_or_else(|| Ok(Instantiation::default()));
        let instantiation = of_block.and_then(|within| Ok(within.and(&instantiation_of(func)?)));
        let (instantiation, uninstantiated) = match instantiation {
            Ok(instantiation) => (instantiation, None),
            Err(why) => (Instantiation::default(), Some(why)),
        };
        let scope = self.own.scope(&placed.module);
        let args = args_of(func, &instantiation, &scope);
        let returned = return_type_of(func).map_or(Returned::Value, |ty| {
            Returned::of(&instantiation.instantiate(&ty), is_property, &scope)
        });
        let why = why.or(args.is_none().then_some("its parameters cannot be parsed"));
        let args = args.unwrap_or_default();
        let why = why.map(str::to_string).or(uninstantiated);
        let why = why.or_else(|| self.without_its_mock(func));
        let why = why.or_else(|| {
            if is_property {
                None
            } else {
                self.why_not_implicit(func)
            }
        });
        let why = why.or_else(|| {
            for arg in &args {
                match self
                    .own
                    .needed(&arg.param.generated, &placed.module, placed.owner.as_ref())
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
        let runner = format!("__rsfx_pbt_{}_{}", self.properties.len(), func.name.stem());
        let kind = classify_property(func, is_property, returned.verdict());
        let covers = func
            .contracts
            .iter()
            .filter(|one| one.kind == ContractKind::Covers)
            .enumerate()
            .map(|(index, one)| (cover_id(placed, index), one));
        let own_literals = numbers_of(func, program);
        let of_name = self.literals.entry(name.clone()).or_default();
        let more = self
            .more_literals
            .and_then(|more| more.get(&name)?.get(of_name.len()));
        let literals = match more {
            Some(more) => own_literals.and(more),
            None => own_literals.clone(),
        };
        of_name.push(own_literals);
        let property = Property {
            func,
            literals,
            covers: covers.collect(),
            args,
            instantiation: instantiation.clone(),
            mocks,
            sites: self.sites.get(&func.body).map_or(&[], Vec::as_slice),
            name: &name,
            call: {
                let own = checking_name(func, CoversIn::Counted);
                let own = format!("{}{}", own.written(), instantiation.turbofish);
                if within.is_some() {
                    format!("Self::{own}")
                } else {
                    own
                }
            },
            is_property,
            returned,
            kind,
            runner: &runner,
            cases: self.asked.cases.unwrap_or(cfg.cases),
            seed: self.asked.seed.unwrap_or(cfg.seed),
        };
        out.push('\n');
        out.push_str(&cfg::text_in(&func.attr_text()));
        emit_property_runner(&property, self.symbols, &self.mocked, out)?;
        self.properties.push(name.clone());
        Ok(Some((runner, name, kind)))
    }

    /// Whether the effect has a mock: a built-in one, or a `#[mock]` type.
    fn has_mock(&self, effect: &Effect) -> bool {
        let built_in = self.mocked.get(effect).copied().flatten();
        built_in.is_some() || self.mock_for(effect).is_some()
    }

    /// Why a function is not tested whose mock exists only under another configuration.
    fn without_its_mock(&self, func: &FnDecl) -> Option<String> {
        let is_left_out = |effect: &&Effect| {
            let mocks = self.left_out.mocks.iter().flatten();
            !self.has_mock(effect) && mocks.into_iter().any(|of| self.symbols.covers(of, effect))
        };
        let effect = func.effects.iter().find(is_left_out);
        effect.map(|_| "its mock is excluded by `#[cfg]`".to_string())
    }

    /// Why a function without `#[property]` is not tested: it has an effect without a mock, so it
    /// would do real I/O.
    fn why_not_implicit(&self, func: &FnDecl) -> Option<String> {
        let effect = func.effects.iter().find(|effect| !self.has_mock(effect))?;
        let mark = match self.declared.contains_key(effect) {
            true => format!(" (add `#[mock({effect})]` to a type that handles it)"),
            false => String::new(),
        };
        let effect = self.symbols.shown(effect, &Open::new());
        Some(format!(
            "it has the effect `{effect}`, for which there is no mock{mark}"
        ))
    }
}

/// The concrete types and values for the generic parameters of a function.
fn instantiation_of(func: &FnDecl) -> Result<Instantiation, String> {
    let head = syn::parse_str::<syn::ItemFn>(&head_of(func));
    // rustc reports a head that does not parse.
    head.map_or_else(
        |_| Ok(Instantiation::default()),
        |head| Instantiation::of(&head.sig.generics),
    )
}

/// An argument of a tested function.
struct Arg {
    /// The parameter's pattern: a name, or a destructuring pattern.
    pattern: String,
    param: ParamGen,
}

/// The type that a function returns, if it is written.
fn return_type_of(func: &FnDecl) -> Option<syn::Type> {
    // rustc reports a head that does not parse.
    let head = syn::parse_str::<syn::ItemFn>(&head_of(func)).ok()?;
    match head.sig.output {
        syn::ReturnType::Type(_, ty) if func.return_type.is_some() => Some(*ty),
        _ => None,
    }
}

/// What the runner does with the return value of a function.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Returned {
    /// It says whether the property holds.
    Verdict(Verdict),
    /// The runner records whether it is `None`.
    Option,
    /// The runner records whether it is an `Err`.
    Result,
    /// Nothing.
    Value,
}

impl Returned {
    /// `ty` is the return type, as written in the module `scope`.
    fn of(ty: &syn::Type, is_property: bool, scope: &TypeScope<'_>) -> Self {
        match scope.head(ty) {
            Head::Primitive("bool") if is_property => Self::Verdict(Verdict::Bool),
            Head::Option(value)
                if is_property
                    && matches!(scope.resolve(value.clone()), Head::Primitive("bool")) =>
            {
                Self::Verdict(Verdict::OptionBool)
            }
            Head::Option(_) => Self::Option,
            Head::Result(_) => Self::Result,
            Head::Own(..) | Head::Primitive(_) | Head::Other => Self::Value,
        }
    }

    fn verdict(self) -> Option<Verdict> {
        match self {
            Self::Verdict(verdict) => Some(verdict),
            Self::Option | Self::Result | Self::Value => None,
        }
    }
}

/// The arguments, including `self` under the name `__rsfx_self`. `scope` is the module of the
/// function.
fn args_of(
    func: &FnDecl,
    instantiation: &Instantiation,
    scope: &TypeScope<'_>,
) -> Option<Vec<Arg>> {
    let head = syn::parse_str::<syn::ItemFn>(&format!("fn f{}{} {{}}", func.generics, func.params));
    let inputs = head.ok()?.sig.inputs;
    let args = inputs.into_iter().map(|input| match input {
        syn::FnArg::Receiver(this) => Arg {
            pattern: "__rsfx_self".to_string(),
            param: ParamGen::of(&instantiation.instantiate_param(&this.ty), scope),
        },
        syn::FnArg::Typed(input) => Arg {
            pattern: input.pat.to_token_stream().to_string(),
            param: ParamGen::of(&instantiation.instantiate_param(&input.ty), scope),
        },
    });
    Some(args.collect())
}

struct Property<'a> {
    func: &'a FnDecl,
    literals: Literals,
    /// Its `covers`, each with its id in the runner.
    covers: Vec<(String, &'a Contract)>,
    args: Vec<Arg>,
    instantiation: Instantiation,
    mocks: Vec<UsedMock>,
    /// Its coverage sites.
    sites: &'a [Site],
    /// With its module and its type.
    name: &'a str,
    call: String,
    /// Whether it is a `#[property]`.
    is_property: bool,
    returned: Returned,
    kind: PropertyKind,
    runner: &'a str,
    cases: usize,
    seed: u64,
}

fn emit_property_runner(
    property: &Property<'_>,
    symbols: &Symbols,
    mocked: &BTreeMap<Effect, Option<BuiltInMock>>,
    out: &mut String,
) -> Result<(), LoweringError> {
    let &Property {
        func,
        ref literals,
        ref covers,
        ref args,
        ref instantiation,
        ref mocks,
        sites,
        name,
        ref call,
        is_property,
        returned,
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
                cap_setup.push_str("        let mut __rsfx_clock = crate::__rsfx::__RsfxSimClock(__rsfx_rng.next_u64() % 10_000_000);\n");
                cap_args.push(format!("{borrow} __rsfx_clock"));
            }
            Some(BuiltInMock::Draw) => {
                cap_setup.push_str("        let mut __rsfx_draw = crate::__rsfx::__RsfxSimDraw(crate::__rsfx::__RsfxRng::new(__rsfx_seed ^ 0x9E37_79B9_7F4A_7C15));\n");
                cap_args.push(format!("{borrow} __rsfx_draw"));
            }
            None => {
                return Err(LoweringError(format!(
                    "property `{name}` has effect `{effect}`, which has no mock: add `#[mock({effect})]` to a type that handles it (built-in mocks exist for a `Clock` with only `fn now(&self) -> u64` and a `Draw` with only `fn next_u64(&mut self) -> u64`)"
                )));
            }
        }
    }

    let values = args
        .iter()
        .enumerate()
        .map(|(at, arg)| arg.param.pass(&format!("__rsfx_{at}")));
    let call_args = values.chain(cap_args).collect::<Vec<_>>().join(", ");
    let all_requires: Vec<String> = requires
        .iter()
        .map(|one| {
            format!(
                "({})",
                renamed(
                    &instantiation.expr(one),
                    &Word::from_source("self"),
                    "__rsfx_self"
                )
            )
        })
        .collect();
    let req_cond = if requires.is_empty() {
        "true".to_string()
    } else {
        all_requires.join(" && ")
    };

    // The function checks its `ensures` itself.
    let returned_code = match returned {
        Returned::Verdict(Verdict::Bool) => {
            "            ::core::assert!(result, \"property returned false\");\n"
        }
        Returned::Verdict(Verdict::OptionBool) => {
            "            let ::core::option::Option::Some(result) = result else { return ::core::option::Option::None; };\n            ::core::assert!(result, \"property returned false\");\n"
        }
        // Record whether the function succeeded or returned `Err` / `None`.
        Returned::Result => "            crate::__rsfx::__rsfx_outcome(result.is_ok(), \"Err\");\n",
        Returned::Option => {
            "            crate::__rsfx::__rsfx_outcome(result.is_some(), \"None\");\n"
        }
        Returned::Value => "",
    };
    let sites: String = sites
        .iter()
        .map(|site| {
            let predecessor = match &site.predecessor {
                Some(id) => format!("::core::option::Option::Some({id:?})"),
                None => "::core::option::Option::None".to_string(),
            };
            format!("({:?}, {}, {predecessor}), ", site.id, site.line)
        })
        .collect();
    let covers: String = covers
        .iter()
        .map(|(id, one)| {
            let (expr, line) = (&one.expr, one.span.line);
            let clause = format!("{} {expr}", one.kind.word());
            format!("crate::__rsfx::__RsfxCover {{ id: {id:?}, clause: {clause:?}, expr: {expr:?}, line: {line} }}, ")
        })
        .collect();
    let types: Vec<String> = args
        .iter()
        .map(|arg| arg.param.generated.to_token_stream().to_string())
        .collect();
    let descriptions: String = args
        .iter()
        .zip(&types)
        .map(|(arg, ty)| {
            let shown = arg.pattern.replace("__rsfx_self", "self");
            let shown = shown.strip_prefix("mut ").unwrap_or(&shown);
            format!("crate::__rsfx::__rsfx_arg::<{ty}>({shown:?}), ")
        })
        .collect();
    let build = |on_failure: &str| -> String {
        let one = |(at, ty): (usize, &String)| {
            format!(
                "let ::core::option::Option::Some(mut __rsfx_{at}) = <{ty} as crate::__rsfx::__RsfxGen>::build(&__rsfx_trees[{at}]) else {{ return {on_failure}; }}; "
            )
        };
        let mocked = |(at, mock): (usize, &UsedMock)| {
            let (id, of) = (mock.id, &mock.of);
            let at = types.len() + at;
            format!(
                "let ::core::option::Option::Some(mut __rsfx_mock_{id}) = crate::__rsfx::__rsfx_mock_value::<dyn {of}>({id}, &__rsfx_trees[{at}]) else {{ return {on_failure}; }}; "
            )
        };
        let args: String = types.iter().enumerate().map(one).collect();
        args + &mocks.iter().enumerate().map(mocked).collect::<String>()
    };
    let ids: Vec<usize> = mocks.iter().map(|mock| mock.id).collect();
    let mocked: String = ids
        .iter()
        .map(|id| format!("crate::__rsfx::__rsfx_mock({id}).expect(\"a mock\").arg, "))
        .collect();
    let (build_for_requires, build_for_check) =
        (build("false"), build("::core::option::Option::Some(true)"));
    let bindings: String = args
        .iter()
        .enumerate()
        .map(|(at, arg)| arg.param.bind(&arg.pattern, &format!("__rsfx_{at}")))
        .collect();
    let Literals {
        ints,
        wide_ints,
        floats,
    } = literals;
    let requires = requires
        .iter()
        .map(|r| format!("`{r}`"))
        .collect::<Vec<_>>()
        .join(", ");
    let kind_expr = kind.prelude_expr();
    // A `requires` that panics (an overflowing sum) is not satisfied.
    out.push_str(&format!(
        r#"pub(crate) fn {runner}() -> crate::__rsfx::__RsfxRan {{
    let __rsfx_ids: &[::core::primitive::usize] = &{ids:?};
    if __rsfx_ids.iter().any(|__rsfx_id| crate::__rsfx::__rsfx_mock(*__rsfx_id).is_none()) {{ return crate::__rsfx::__rsfx_no_mock(); }}
    let __rsfx_requires = |__rsfx_trees: &[crate::__rsfx::__RsfxTree]| -> ::core::primitive::bool {{
        crate::__rsfx::__rsfx_caught(|| -> ::core::primitive::bool {{ {build_for_requires}{bindings}{req_cond} }}).unwrap_or(false)
    }};
    let __rsfx_check = |__rsfx_case: ::core::primitive::u64, __rsfx_trees: &[crate::__rsfx::__RsfxTree]| -> ::core::option::Option<::core::primitive::bool> {{
        let mut __rsfx_rng = crate::__rsfx::__RsfxRng::new(__rsfx_case);
        let __rsfx_seed = __rsfx_case;
{cap_setup}        crate::__rsfx::__rsfx_caught(move || -> ::core::option::Option<::core::primitive::bool> {{
            {build_for_check}let result = {call}({call_args});
{returned_code}            let _ = result;
            ::core::option::Option::Some(true)
        }}).unwrap_or(::core::option::Option::Some(false))
    }};
    crate::__rsfx::__rsfx_test(&crate::__rsfx::__RsfxProperty {{
        name: {name:?},
        cases: {cases},
        seed: {base_seed},
        ints: &{ints:?},
        wide_ints: &{wide_ints:?},
        floats: &{floats:?},
        requires: {requires:?},
        is_property: {is_property},
        kind: {kind_expr},
        args: &[{descriptions}{mocked}],
        sites: &[{sites}],
        covers: &[{covers}],
        satisfies_requires: &__rsfx_requires,
        check: &__rsfx_check,
    }})
}}
"#
    ));
    Ok(())
}

/// The numeric literals of a property, by the kind of value that they are used for.
#[derive(Debug, Clone, Default)]
pub struct Literals {
    /// The integers that fit a `u64`, sorted.
    ints: Vec<i128>,
    /// The integers above `u64::MAX`, sorted.
    wide_ints: Vec<u128>,
    /// Sorted.
    floats: Vec<f64>,
}

impl Literals {
    /// Returns the literals of both. If `other` has all of these, the result is `other`.
    fn and(&self, other: &Self) -> Self {
        let ints: BTreeSet<i128> = self.ints.iter().chain(&other.ints).copied().collect();
        let wide_ints = self.wide_ints.iter().chain(&other.wide_ints);
        let wide_ints: BTreeSet<u128> = wide_ints.copied().collect();
        let mut floats = [&self.floats[..], &other.floats].concat();
        floats.sort_by(f64::total_cmp);
        floats.dedup();
        Self {
            ints: ints.into_iter().collect(),
            wide_ints: wide_ints.into_iter().collect(),
            floats,
        }
    }
}

/// The numeric literals in the property and in the constants of its file: its behaviour may change
/// at these values. Only 128-bit arguments use an integer literal above `u64::MAX`.
fn numbers_of(func: &FnDecl, program: &Program) -> Literals {
    fn collect(
        tokens: TokenStream,
        ints: &mut BTreeSet<i128>,
        wide_ints: &mut BTreeSet<u128>,
        floats: &mut Vec<f64>,
    ) {
        for token in tokens {
            match token {
                TokenTree::Group(group) => collect(group.stream(), ints, wide_ints, floats),
                TokenTree::Literal(literal) => match syn::Lit::new(literal) {
                    syn::Lit::Int(int) => match int.base10_parse::<u64>() {
                        Ok(int) => {
                            ints.insert(i128::from(int));
                        }
                        // A literal above `u128::MAX` is a value of no integer type.
                        Err(_) => wide_ints.extend(int.base10_parse::<u128>()),
                    },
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
    let (mut ints, mut wide_ints, mut floats) = (BTreeSet::new(), BTreeSet::new(), Vec::new());
    for tokens in texts.filter_map(|text| text.parse().ok()) {
        collect(tokens, &mut ints, &mut wide_ints, &mut floats);
    }
    floats.extend(ints.iter().map(|int| *int as f64));
    floats.sort_by(f64::total_cmp);
    floats.dedup();
    Literals {
        ints: ints.into_iter().collect(),
        wide_ints: wide_ints.into_iter().collect(),
        floats,
    }
}

/// The configuration of the `#[property]` among the attributes, if there is one.
fn parse_property_attr(attrs: &[Attr]) -> Result<Option<PropertyConfig>, LoweringError> {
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
                    return Err(LoweringError(format!(
                        "invalid `#[property(...)]` option `{p}`"
                    )));
                };
                match k.trim() {
                    "cases" => cfg.cases = v.trim().parse()?,
                    "seed" => cfg.seed = v.trim().parse()?,
                    other => {
                        return Err(LoweringError(format!(
                            "unknown `#[property(...)]` option `{other}`"
                        )));
                    }
                }
            }
            return Ok(Some(cfg));
        }
    }
    Ok(None)
}

const PBT_RUNTIME_PRELUDE: &str = include_str!("pbt_prelude.rs");
/// The part of the runtime that only `rsfx mutate` needs.
const PBT_MUTATION_PRELUDE: &str = include_str!("pbt_mutation_prelude.rs");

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
        let (left_out, asked) = (LeftOut::default(), TestOptions::default());
        let runner = RunnerOptions::default();
        let lowered = lower_to_pbt(&program, None, &left_out, &asked, &runner).unwrap();
        assert_eq!(lowered.properties, vec!["monotonic"]);
        assert!(lowered.code.contains("struct __RsfxSimClock"));
        assert!(
            lowered
                .code
                .contains("fn __rsfx_pbt_0_monotonic() -> crate::__rsfx::__RsfxRan")
        );
        assert!(lowered.code.contains("seed: 7,"));
    }

    #[test]
    fn the_runner_marks_a_failed_property_as_failed_tests_reads_it() {
        let program = parse_program("fn f() -> bool ensures result { true }").unwrap();
        let (left_out, asked) = (LeftOut::default(), TestOptions::default());
        let runner = RunnerOptions::default();
        let lowered = lower_to_pbt(&program, None, &left_out, &asked, &runner).unwrap();
        assert!(!lowered.code.contains(FAILED_PLACEHOLDER));
        let print = format!("::std::eprintln!(\"{FAILED}{{name}}\")");
        assert_eq!(lowered.code.matches(&print).count(), 1);
        let stderr = format!("{FAILED}f\n{FAILED}other\nf\n");
        assert_eq!(failed_tests(&stderr, &lowered.properties), ["f"]);
    }
}
