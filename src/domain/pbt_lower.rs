use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Result, bail};
use proc_macro2::{TokenStream, TokenTree};
use quote::ToTokens;

use crate::domain::ast::{ContractKind, Effect, EffectTraitDecl, FnDecl, Item, Program};
use crate::domain::fitted::Fitted;
use crate::domain::lower::{LoweredRust, lower_with, renamed};
use crate::domain::own_types::{Given, OwnTypes, cfg_of, cfgs};
use crate::domain::symbols::{Open, Placed, Symbols, head_of, submodule};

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

/// Lower an `.rsfx` program into a deterministic PBT runner binary with SplitMix64 PRNG,
/// `requires` filtering, shrinking, and automatic `Clock`/`Draw` mocks.
pub fn lower_to_pbt(program: &Program, asked: &Asked) -> Result<LoweredPbt> {
    let symbols = Symbols::of(program);
    let mut walk = Walk {
        symbols: &symbols,
        own: OwnTypes::of(program, &symbols),
        needed: BTreeSet::new(),
        asked,
        mocked: mocked_effects(program),
        properties: Vec::new(),
        skipped: Vec::new(),
        at_end: BTreeMap::new(),
    };
    walk.module(program, "")?;
    if let Some(only) = &asked.only
        && walk.properties.is_empty()
        && walk.skipped.is_empty()
    {
        bail!("nothing that `rsfx test` tries has `{only}` in its name");
    }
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

    let base = lower_with(program, &at_end);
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
    let mut run: Vec<(&'static str, fn() -> Result<bool, String>)> = Vec::new();
    __rsfx_tests(&mut run);
    let left_out = all.iter().filter(|name| run.iter().all(|(ran, _)| ran != *name));
    skipped.extend(left_out.map(|name| (*name, "its `cfg` leaves it out".to_string())));
    let mut failed = 0usize;
    let mut tried = 0usize;
    for ((name, _), (said, lines)) in run.iter().zip(__rsfx_run_all(&run)) {{
        for (is_error, line) in lines {{
            if is_error {{ eprintln!("{{line}}") }} else {{ println!("{{line}}") }}
        }}
        match said {{
            Ok(true) => tried += 1,
            Ok(false) => {{ failed += 1; eprintln!("FAIL {{name}}"); }}
            Err(why) => skipped.push((*name, why)),
        }}
    }}
    for (name, why) in &skipped {{
        eprintln!("SKIPPED {{name}}: {{why}}");
    }}
    if failed > 0 {{ std::process::exit(1); }}
    match (tried, skipped.len()) {{
        (0, 0) => println!("NO PROPERTY TESTS"),
        // Nothing was tested, though something was to be.
        (0, _) => std::process::exit(1),
        (ran, 0) => println!("ALL {{ran}} PROPERTY TEST(S) PASSED"),
        (ran, not) => println!("{{ran}} PROPERTY TEST(S) PASSED, {{not}} SKIPPED"),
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

/// The effects there is a mock for: a `Clock` and a `Draw` with the one method the mock has.
fn mocked_effects(program: &Program) -> BTreeMap<Effect, bool> {
    fn collect(program: &Program, mocked: &mut BTreeMap<Effect, bool>) {
        for item in &program.items {
            match item {
                Item::EffectTrait(decl) => {
                    let fits = mock_of(decl).is_some();
                    let all_fit = mocked.entry(decl.effect.clone()).or_insert(true);
                    *all_fit &= fits;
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

/// The handler `rsfx test` gives for an effect trait, to stand beside the trait.
fn mock_of(decl: &EffectTraitDecl) -> Option<&'static str> {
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
        ("Clock", "now", false) => Some(
            "\nimpl Clock for crate::__RsfxSimClock {\n    fn now(&self) -> u64 { self.0 }\n}\n",
        ),
        ("Draw", "next_u64", true) => Some(
            "\nimpl Draw for crate::__RsfxSimDraw {\n    fn next_u64(&mut self) -> u64 { self.0.next_u64() }\n}\n",
        ),
        _ => None,
    }
}

/// Goes through the modules of a program for its properties.
struct Walk<'a> {
    symbols: &'a Symbols,
    own: OwnTypes<'a>,
    /// The types of the program that inputs are made of.
    needed: BTreeSet<(String, String)>,
    asked: &'a Asked,
    /// Whether each effect trait of the program has a mock.
    mocked: BTreeMap<Effect, bool>,
    properties: Vec<String>,
    /// The properties that cannot be run, and why.
    skipped: Vec<(String, String)>,
    /// What stands at the end of each module: there a runner sees what the property sees.
    at_end: BTreeMap<String, String>,
}

impl Walk<'_> {
    /// Whether the module has something to run, in it or below it.
    fn module(&mut self, program: &Program, module: &str) -> Result<bool> {
        let mut end = String::new();
        let mut calls = String::new();
        for item in &program.items {
            match item {
                Item::EffectTrait(decl) => end.push_str(mock_of(decl).unwrap_or_default()),
                Item::Function(func) => {
                    let placed = Placed::function(func, module);
                    if let Some((runner, name)) = self.property(&placed, None, program, &mut end)? {
                        let cfg = cfg_of(&func.attrs);
                        calls.push_str(&format!("    {cfg}run.push(({name:?}, {runner}));\n"));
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
                        if let Some((runner, name)) = made
                            && let Ok(within) = within.as_ref()
                        {
                            let ty = within.held(&header.self_ty).to_token_stream();
                            let of_block = cfgs(&header.attrs);
                            let cfg = format!("{of_block}{}", cfg_of(&placed.func.attrs));
                            end.push_str(&format!("\n{of_block}impl {ty} {{{runners}}}\n"));
                            calls.push_str(&format!(
                                "    {cfg}run.push(({name:?}, <{ty}>::{runner}));\n"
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
                    let cfg = cfg_of(attrs);
                    calls.push_str(&format!("    {cfg}{name}::__rsfx_tests(run);\n"));
                }
                _ => {}
            }
        }
        let any = !calls.is_empty();
        if any || module.is_empty() {
            end.push_str(&format!(
                "\npub(crate) fn __rsfx_tests(run: &mut Vec<(&'static str, fn() -> Result<bool, String>)>) {{\n{calls}}}\n"
            ));
        }
        self.at_end.insert(module.to_string(), end);
        Ok(any)
    }

    /// The name of the runner of a property and of the property, if it is one that can be run.
    fn property(
        &mut self,
        placed: &Placed<'_>,
        within: Option<&Result<Fitted, String>>,
        program: &Program,
        out: &mut String,
    ) -> Result<Option<(String, String)>> {
        let func = &*placed.func;
        let (cfg, is_asked) = match parse_property_attr(&func.attrs)? {
            Some(cfg) => (cfg, true),
            // What a function says of itself is tried unasked, where that can be done.
            None if func
                .contracts
                .iter()
                .any(|one| one.kind == ContractKind::Ensures) =>
            {
                (PropertyConfig::default(), false)
            }
            None => return Ok(None),
        };
        let name = [
            placed.module.as_str(),
            placed.owner.as_deref().unwrap_or(""),
            &func.name,
        ];
        let name = name
            .into_iter()
            .filter(|part| !part.is_empty())
            .collect::<Vec<_>>()
            .join("::");
        if self
            .asked
            .only
            .as_ref()
            .is_some_and(|only| !name.contains(only.as_str()))
        {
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
        if let Some(why) = why {
            self.skipped.push((name, why));
            return Ok(None);
        }
        let runner = format!("__rsfx_pbt_{}_{}", self.properties.len(), func.name);
        let property = Property {
            func,
            args,
            fitted: fitted.clone(),
            name: &name,
            call: {
                // A `const fn` does not check what it `ensures`; what checks it stands beside it.
                let is_const = func
                    .visibility
                    .split_whitespace()
                    .any(|word| word == "const");
                let ensures = func
                    .contracts
                    .iter()
                    .any(|one| one.kind == ContractKind::Ensures);
                let own = match is_const && ensures {
                    true => format!("__rsfx_checked_{}", func.name.trim_start_matches("r#")),
                    false => func.name.clone(),
                };
                let own = format!("{own}{}", fitted.given);
                if within.is_some() {
                    format!("Self::{own}")
                } else {
                    own
                }
            },
            is_asked,
            runner: &runner,
            cases: self.asked.cases.unwrap_or(cfg.cases),
            seed: self.asked.seed.unwrap_or(cfg.seed),
        };
        out.push('\n');
        out.push_str(&cfg_of(&func.attrs));
        emit_property_runner(&property, program, self.symbols, &self.mocked, out)?;
        self.properties.push(name.clone());
        Ok(Some((runner, name)))
    }

    /// Why a function that nobody asked to be tested is not: it would reach outside.
    fn not_unasked(&self, func: &FnDecl) -> Option<String> {
        let has_mock = |effect: &&Effect| self.mocked.get(effect) == Some(&true);
        let effect = func.effects.iter().find(|effect| !has_mock(effect))?;
        Some(format!(
            "it has the effect `{effect}`, for which there is no mock"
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
    args: Vec<Arg>,
    fitted: Fitted,
    /// With its module and its type.
    name: &'a str,
    call: String,
    /// Whether it is a `#[property]`.
    is_asked: bool,
    runner: &'a str,
    cases: usize,
    seed: u64,
}

fn emit_property_runner(
    property: &Property<'_>,
    program: &Program,
    symbols: &Symbols,
    mocked: &BTreeMap<Effect, bool>,
    out: &mut String,
) -> Result<()> {
    let &Property {
        func,
        ref args,
        ref fitted,
        name,
        ref call,
        is_asked,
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
    let returns_bool = is_asked && func.return_type.as_deref() == Some("bool");

    // Capabilities required by this property function that match declared effect traits.
    let mut cap_setup = String::new();
    let mut cap_args = Vec::new();
    for (effect, is_mut) in symbols.capabilities(&func.effects, &Open::new()) {
        let borrow = if is_mut { "&mut" } else { "&" };
        match (&effect, mocked.get(&effect)) {
            (Effect::Clock, Some(true)) => {
                cap_setup.push_str("        let mut __sim_clock = __RsfxSimClock(case_rng.next_u64() % 10_000_000);\n");
                cap_args.push(format!("{borrow} __sim_clock"));
            }
            (_, Some(true)) => {
                cap_setup.push_str("        let mut __sim_draw = __RsfxSimDraw(__RsfxRng::new(case_seed ^ 0x9E37_79B9_7F4A_7C15));\n");
                cap_args.push(format!("{borrow} __sim_draw"));
            }
            _ => bail!(
                "property `{name}` requires effect `{effect}`, which has no built-in deterministic mock yet (supported: a `Clock` with `fn now(&self) -> u64` alone, a `Draw` with `fn next_u64(&mut self) -> u64` alone)"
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
    let ensures_code = match returns_bool {
        true => "            assert!(result, \"property returned false\");\n",
        false => "",
    };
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
        types.iter().enumerate().map(one).collect()
    };
    let (made_to_ask, made_to_try) = (build("false"), build("true"));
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
    // A condition that ends in a panic (a sum that does not fit) is not met.
    out.push_str(&format!(
        r#"pub(crate) fn {runner}() -> Result<bool, String> {{
    use crate::{{__RsfxRng, __RsfxSimClock, __RsfxSimDraw}};
    let __rsfx_meets = |__rsfx_made: &[crate::__RsfxTree]| -> bool {{
        crate::__rsfx_caught(|| -> bool {{ {made_to_ask}{named}{req_cond} }}).unwrap_or(false)
    }};
    let __rsfx_holds = |__rsfx_case: u64, __rsfx_made: &[crate::__RsfxTree]| -> bool {{
        let mut case_rng = __RsfxRng::new(__rsfx_case);
        let case_seed = __rsfx_case;
{cap_setup}        crate::__rsfx_caught(move || -> bool {{
            {made_to_try}let result = {call}({call_args});
{ensures_code}            let _ = result;
            true
        }}).unwrap_or(false)
    }};
    crate::__rsfx_try(&crate::__RsfxAsk {{
        name: {name:?},
        cases: {cases},
        seed: {base_seed},
        ints: &{ints:?},
        floats: &{floats:?},
        requires: {requires:?},
        is_asked: {is_asked},
        args: &[{descriptions}],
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

fn parse_property_attr(attrs: &str) -> Result<Option<PropertyConfig>> {
    for line in attrs.lines() {
        let trimmed = line.trim();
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
        let lowered = lower_to_pbt(&program, &Asked::default()).unwrap();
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
