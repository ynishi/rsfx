//! Checks every configuration of a program, and merges the diagnostics and the lowering to Rust.
//!
//! ```text
//! text --+-- where `unix` ------- diagnostics -+- edits --+--> the diagnostics of the text
//!        +-- where `not(unix)` -- diagnostics -+- edits --+--> one Rust source for all of them
//! ```
//!
//! Each configuration is checked as a separate program. An error in one of them is an error, and
//! the diagnostic names the condition. In each, the macro calls are expanded and the
//! `#[cfg(..)]`s of the expansions evaluated ([`Configured::of`]).
//!
//! A configuration that is probably invalid (see [`SuspectedError`]) is checked, too. An error that only
//! such a configuration has is a warning, which states the doubt: fix it if the configuration is
//! intended, or else reject the configuration with a `compile_error!`.
//!
//! Diagnostics that this module reports, in addition to those of the checks:
//!
//! - [`E0105`](crate::domain::code::RsfxCode::E0105): qualify the called name with its module, or
//!   write the function once for each `#[cfg(..)]`.
//! - [`E0115`](crate::domain::code::RsfxCode::E0115): fix the duplicate definition, or the
//!   `compile_error!`.
//! - [`W0406`](crate::domain::code::RsfxCode::W0406): fix the `#[cfg(..)]` of the code, or remove
//!   the code.

use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use serde::Serialize;

use crate::domain::ast::{About, Diagnostic, Program, Severity};
use crate::domain::cfg::{Atom, CfgSet, KnownCfg};
use crate::domain::cfg_doubt::{AllNames, unresolved_name};
use crate::domain::cfg_strip::{RemovedLines, strip};
use crate::domain::cfg_ways::{
    Configuration, Configurations, Package, PartialCoverage, SuspectedError, Why, configurations,
    distinguishing_condition,
};
use crate::domain::changes::{Changes, PieceEdits, PieceId, edits_of, merged};
use crate::domain::code::RsfxCode;
use crate::domain::effect_check::{check_with, effects_declared_twice};
use crate::domain::macros::{Configured, GatedCode};
use crate::domain::symbols::Symbols;

/// If there are at most this many configurations, all of them are checked.
const MOST: usize = 64;

/// The result of checking a program.
#[derive(Debug, Default)]
pub struct CheckResult {
    pub diagnostics: Vec<Diagnostic>,
    pub changes: Changes,
    pub coverage: Coverage,
}

/// How many configurations of a program were checked, and which were not.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
pub struct Coverage {
    /// The number of configurations that were checked.
    #[serde(rename = "ways")]
    pub configurations: usize,
    /// Set if not every configuration was checked.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub part: Option<PartialCoverage>,
    /// The configurations that were treated as invalid.
    #[serde(rename = "left_out", skip_serializing_if = "Vec::is_empty")]
    pub excluded: Vec<Excluded>,
}

/// Configurations that were treated as invalid, and why.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Excluded {
    #[serde(rename = "where")]
    pub condition: String,
    pub name: String,
    pub why: Why,
    pub file: Option<String>,
    pub line: usize,
}

impl Coverage {
    /// The report, one line for each entry.
    pub fn lines(&self) -> Vec<String> {
        let mut lines: Vec<String> = self.excluded.iter().map(ToString::to_string).collect();
        if let Some(part) = &self.part {
            let how = match part.every_three {
                true => ": every combination of three predicates is covered",
                false => ", but not every combination of three predicates is covered",
            };
            lines.push(format!("checked {}{how}", self.how_many(part)));
        }
        lines
    }

    /// The number of checked configurations, out of how many.
    pub fn how_many(&self, part: &PartialCoverage) -> String {
        let configurations = self.configurations;
        match part.of_at_most {
            Some(count) => {
                format!("{configurations} of at most {count} `#[cfg(..)]` configurations")
            }
            None => {
                format!("{configurations} of more `#[cfg(..)]` configurations than can be counted")
            }
        }
    }
}

impl fmt::Display for Excluded {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let how = describe(self.why);
        let at = location(self.file.as_deref(), self.line);
        write!(
            f,
            "{}: `{}` is {how} ({at}), so this configuration is treated as invalid",
            self.condition, self.name
        )
    }
}

fn describe(why: Why) -> &'static str {
    match why {
        Why::Duplicate => "defined more than once",
        Why::Unresolved => "unresolved",
    }
}

fn location(file: Option<&str>, line: usize) -> String {
    match file {
        Some(file) => format!("{file}:{line}"),
        None => format!("line {line}"),
    }
}

/// The note that follows a diagnostic of a probably invalid configuration.
pub fn doubt_note(doubt: &SuspectedError, there: &str) -> String {
    format!(
        "; {there} `{}` is {} ({}), so this configuration is probably invalid: reject it with a `compile_error!`, or fix the name",
        doubt.name,
        describe(doubt.why),
        location(doubt.file.as_deref(), doubt.line),
    )
}

/// Finds names that are unresolved in one configuration and defined in another.
pub struct UnresolvedNames<'a> {
    program: &'a Program,
    package: &'a Package,
    /// [`Configurations::options`].
    options: BTreeSet<Atom>,
    all_names: OnceCell<AllNames>,
}

impl<'a> UnresolvedNames<'a> {
    pub fn new(program: &'a Program, package: &'a Package, options: BTreeSet<Atom>) -> Self {
        Self {
            program,
            package,
            options,
            all_names: OnceCell::new(),
        }
    }

    /// The configuration `on` of the program.
    pub fn known(&self, on: &CfgSet) -> KnownCfg {
        KnownCfg::among(on.clone(), self.options.clone())
    }

    /// The first unresolved name in `stripped`, which is the program in the configuration `on`.
    pub fn of(&self, stripped: &Program, on: &CfgSet) -> Option<SuspectedError> {
        let all_names = || AllNames::of(&Configured::of(self.program, None));
        let all_names = self.all_names.get_or_init(all_names);
        let cfg = self.known(on);
        let configured = Configured::of(stripped, Some(&cfg));
        unresolved_name(&configured, all_names, self.package.crates.as_ref())
    }
}

/// The result of checking one configuration.
pub struct Checked {
    on: Vec<CfgSet>,
    program: Program,
    removed: RemovedLines,
    diagnostics: Vec<Diagnostic>,
    edits: BTreeMap<PieceId, PieceEdits>,
    doubt: OnceCell<Option<SuspectedError>>,
}

/// Checks a list of configurations, and returns the results in the same order.
pub type CheckAll<'a> =
    &'a dyn Fn(Vec<Vec<CfgSet>>, &(dyn Fn(Vec<CfgSet>) -> Checked + Sync)) -> Vec<Checked>;

/// Checks them sequentially.
#[cfg(test)]
pub fn in_turn(
    all: Vec<Vec<CfgSet>>,
    check: &(dyn Fn(Vec<CfgSet>) -> Checked + Sync),
) -> Vec<Checked> {
    all.into_iter().map(check).collect()
}

/// Every `#[cfg(..)]` has the same value in all of `on`. `options` is [`Configurations::options`].
fn check_configuration(program: &Program, on: Vec<CfgSet>, options: &BTreeSet<Atom>) -> Checked {
    let first = on.first().cloned().unwrap_or_default();
    let cfg = KnownCfg::among(first.clone(), options.clone());
    let (stripped, removed) = strip(program, &cfg);
    let (diagnostics, edits) = {
        let configured = Configured::of(&stripped, Some(&cfg));
        let symbols = Symbols::of(&configured);
        (
            check_with(&configured, &symbols),
            edits_of(program, &stripped, Some(&first), &symbols),
        )
    };
    Checked {
        diagnostics,
        edits,
        doubt: OnceCell::new(),
        on,
        program: stripped,
        removed,
    }
}

/// Checks every configuration of a program. If two declarations define one effect, only that is
/// reported: other diagnostics about conflated effects would be unreliable.
pub fn judge(program: &Program, package: &Package, check_all: CheckAll<'_>) -> CheckResult {
    let whole = Configured::of(program, None);
    let as_written = |diagnostics: Option<Vec<Diagnostic>>| {
        let symbols = Symbols::of(&whole);
        CheckResult {
            diagnostics: diagnostics.unwrap_or_else(|| check_with(&whole, &symbols)),
            changes: Changes::of(program, &symbols),
            coverage: Coverage {
                configurations: 1,
                ..Coverage::default()
            },
        }
    };
    let duplicates = effects_declared_twice(program);
    if !duplicates.is_empty() {
        return as_written(Some(duplicates));
    }
    let Some(chosen) = configurations(&whole, package, MOST) else {
        return as_written(None);
    };
    if chosen.all.is_empty() {
        return as_written(Some(vec![no_valid_configuration(&chosen)]));
    }
    let excluded = chosen.duplicates.into_iter().filter_map(|one| {
        Some(Excluded {
            condition: one.condition?,
            name: one.name,
            why: Why::Duplicate,
            file: one.file,
            line: one.line,
        })
    });
    let mut coverage = Coverage {
        configurations: chosen.all.len(),
        part: chosen.part,
        excluded: excluded.collect(),
    };
    let all = chosen
        .all
        .into_iter()
        .map(|Configuration { on, doubt }| (on, doubt));
    let (all, doubts): (Vec<Vec<CfgSet>>, Vec<Option<SuspectedError>>) = all.unzip();
    let options = chosen.options;
    let checked = check_all(all, &|on| check_configuration(program, on, &options));
    for (config, doubt) in checked.iter().zip(doubts) {
        if doubt.is_some() {
            let _ = config.doubt.set(doubt);
        }
    }
    let merge = Merge {
        program,
        gated: &whole.gated,
        checked,
        unresolved: UnresolvedNames::new(program, package, options),
        is_exhaustive: coverage.part.as_ref().is_none_or(|part| part.every_three),
    };
    let mut diagnostics = merge.diagnostics();
    let (changes, conflicts) = merge.changes(&mut coverage);
    // An existing error may be the cause of the conflict.
    if !diagnostics.iter().any(Diagnostic::is_error) {
        diagnostics.extend(conflicts);
    }
    CheckResult {
        diagnostics,
        changes,
        coverage,
    }
}

/// The diagnostic for a program with no valid configuration, of which nothing is checked.
fn no_valid_configuration(chosen: &Configurations) -> Diagnostic {
    let duplicate = chosen.duplicates.first();
    let (file, line, why) = match (&chosen.compile_error, duplicate) {
        (_, Some(one)) => {
            let why = format!(" (duplicate definition of `{}`)", one.name);
            (&one.file, one.line, why)
        }
        (Some((file, line)), None) => (file, *line, " (see this `compile_error!`)".to_string()),
        (None, None) => (&None, 1, String::new()),
    };
    let found = match chosen.part.as_ref().is_none_or(|part| part.every_three) {
        true => {
            "no target known to rustc, with any setting of the other `#[cfg(..)]` predicates, gives a valid configuration"
        }
        false => "found no valid `#[cfg(..)]` configuration",
    };
    let message = format!("{found}{why}: nothing was checked");
    Diagnostic::new(RsfxCode::E0115, message, line).in_file(file.as_deref())
}

/// The checked configurations of a program, to be merged.
struct Merge<'a> {
    program: &'a Program,
    /// The code with a `#[cfg(..)]` in the expansions of macros. All of it is on the line of a call,
    /// so [`RemovedLines`] cannot tell which of it a configuration removes.
    gated: &'a [GatedCode],
    checked: Vec<Checked>,
    unresolved: UnresolvedNames<'a>,
    /// Whether code that no checked configuration contains is known to be in no configuration.
    is_exhaustive: bool,
}

impl Merge<'_> {
    /// Why a configuration is probably invalid.
    fn doubt(&self, config: &Checked) -> Option<SuspectedError> {
        let unresolved = || {
            let on = config.on.first().cloned().unwrap_or_default();
            self.unresolved.of(&config.program, &on)
        };
        config.doubt.get_or_init(unresolved).clone()
    }

    /// The condition that distinguishes `these` configurations from `those`.
    fn condition(these: &[&Checked], those: &[&Checked]) -> Option<String> {
        let [these, those] =
            [these, those].map(|all| all.iter().flat_map(|config| &config.on).collect::<Vec<_>>());
        distinguishing_condition(&these, &those)
    }

    fn diagnostics(&self) -> Vec<Diagnostic> {
        let mut out: Vec<Diagnostic> = Vec::new();
        let mut seen: Vec<&Diagnostic> = Vec::new();
        for one in self.checked.iter().flat_map(|config| &config.diagnostics) {
            if !seen.iter().any(|other| other.is_same(one)) {
                seen.push(one);
                out.extend(self.merge_diagnostic(one));
            }
        }
        out.extend(self.unreachable_code());
        out
    }

    /// Turns a diagnostic of one configuration into a diagnostic of the program.
    fn merge_diagnostic(&self, one: &Diagnostic) -> Option<Diagnostic> {
        let present = self
            .checked
            .iter()
            .filter(|config| !config.removed.contains(one));
        let (these, those): (Vec<&Checked>, Vec<&Checked>) =
            present.partition(|config| config.diagnostics.iter().any(|other| other.is_same(one)));
        let condition = Self::condition(&these, &those);
        let mut one = one.clone();
        match one.about {
            About::Unused if condition.is_some() => return None,
            About::Name if condition.is_some() => one.severity = Severity::Warning,
            _ => {}
        }
        if let Some(condition) = &condition {
            one.message.push_str(&format!(" ({condition})"));
        }
        if one.is_error() {
            let doubts: Option<Vec<SuspectedError>> =
                these.iter().map(|config| self.doubt(config)).collect();
            if let Some(doubt) = doubts.and_then(|all| all.into_iter().next()) {
                one.severity = Severity::Warning;
                let there = condition.map_or("in every configuration with this code,", |_| "there");
                one.message.push_str(&doubt_note(&doubt, there));
            }
        }
        Some(one)
    }

    /// Warns about code that no configuration contains.
    fn unreachable_code(&self) -> Vec<Diagnostic> {
        // Code that is in no configuration is not in the first one.
        let first = self.checked.iter().take(1);
        let removed = first.flat_map(|config| config.removed.iter());
        let never = removed.filter(|lines| {
            lines.own_cfg.is_some()
                && self
                    .checked
                    .iter()
                    .all(|config| config.removed.contains_range(lines))
        });
        let message = match self.is_exhaustive {
            true => {
                "no target known to rustc, with any setting of the other `#[cfg(..)]` predicates, gives a valid configuration with this code: it is not checked"
            }
            false => "found no valid `#[cfg(..)]` configuration with this code: it is not checked",
        };
        let written = never.map(|lines| {
            let warning = Diagnostic::new(RsfxCode::W0406, message, lines.first);
            warning.in_file(lines.file.as_deref())
        });
        let expanded = self.gated.iter().filter(|code| self.is_unreachable(code));
        let expanded = expanded.map(|code| {
            let mut warning = Diagnostic::new(RsfxCode::W0406, message, code.line);
            warning.name_macro(Some(code.expanded_from.written()));
            warning.in_file(code.file.as_deref())
        });
        let mut out: Vec<Diagnostic> = Vec::new();
        for warning in written.chain(expanded) {
            if !out.contains(&warning) {
                out.push(warning);
            }
        }
        out
    }

    /// Whether some configuration contains the macro call, and none contains this code of its
    /// expansion.
    fn is_unreachable(&self, code: &GatedCode) -> bool {
        let on = || self.checked.iter().flat_map(|config| &config.on);
        let mut calls = on().filter(|on| code.enclosing.holds(on)).peekable();
        calls.peek().is_some() && !calls.any(|on| code.pred.holds(on))
    }

    fn changes(&self, coverage: &mut Coverage) -> (Changes, Vec<Diagnostic>) {
        let edits: Vec<_> = self.checked.iter().map(|config| &config.edits).collect();
        let mut overridden = BTreeSet::new();
        let (changes, conflicts) = merged(
            self.program,
            &edits,
            &|at| self.doubt(&self.checked[at]).is_some(),
            &mut |at| {
                overridden.insert(at);
            },
        );
        // The generated Rust is not known to be correct for these configurations.
        let mut by_doubt: Vec<(SuspectedError, Vec<&Checked>)> = Vec::new();
        for config in overridden.into_iter().map(|at| &self.checked[at]) {
            let Some(doubt) = self.doubt(config) else {
                continue;
            };
            match by_doubt.iter_mut().find(|(other, _)| *other == doubt) {
                Some((_, same)) => same.push(config),
                None => by_doubt.push((doubt, vec![config])),
            }
        }
        for (doubt, these) in by_doubt {
            let is_other = |config: &&Checked| !these.iter().any(|one| std::ptr::eq(*one, *config));
            let those: Vec<&Checked> = self.checked.iter().filter(is_other).collect();
            coverage.excluded.push(Excluded {
                condition: Self::condition(&these, &those).unwrap_or_default(),
                name: doubt.name,
                why: doubt.why,
                file: doubt.file,
                line: doubt.line,
            });
        }
        let errors = conflicts.into_iter().map(|one| {
            let what = match one.name.as_str() {
                "" => "this code".to_string(),
                name => format!("function `{name}`"),
            };
            let message = format!(
                "{what}: a name in it resolves differently depending on `#[cfg(..)]`, and no single Rust source is correct for every configuration; qualify the name with its module, or write the function once for each configuration"
            );
            Diagnostic::new(RsfxCode::E0105, message, one.line).in_file(one.file.as_deref())
        });
        (changes, errors.collect())
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use syn::visit_mut::{self, VisitMut};

    use super::*;
    use crate::domain::cfg::Atom;
    use crate::domain::lower::lower_to_rust;
    use crate::domain::parser::parse_program;

    fn judged(text: &str) -> (Program, CheckResult) {
        let program = parse_program(text).unwrap_or_else(|error| panic!("{error}\n{text}"));
        let judged = judge(&program, &Package::default(), &in_turn);
        (program, judged)
    }

    // ---- the merged result against each configuration alone, without rsfx in between ----

    /// Lines of source, or nodes under a `#[cfg(..)]` on the preceding line.
    enum Node {
        Text(String),
        Where(&'static str, Vec<Node>),
    }

    fn text(line: impl Into<String>) -> Node {
        Node::Text(line.into())
    }

    /// Writes the source: the full text, or one configuration of it with every line in place.
    fn write(nodes: &[Node], on: Option<&CfgSet>, is_enabled: bool, out: &mut String) {
        for node in nodes {
            match node {
                Node::Text(text) if is_enabled => out.push_str(&format!("{text}\n")),
                Node::Text(text) => out.push_str(&"\n".repeat(text.matches('\n').count() + 1)),
                Node::Where(pred, nodes) => {
                    let holds = on.is_none_or(|on| holds(&syn::parse_str(pred).unwrap(), on));
                    match on {
                        None => out.push_str(&format!("#[cfg({pred})]\n")),
                        Some(_) => out.push('\n'),
                    }
                    write(nodes, on, is_enabled && holds, out);
                }
            }
        }
    }

    fn holds(pred: &syn::Meta, on: &CfgSet) -> bool {
        let read = |list: &syn::MetaList| {
            let all = syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated;
            list.parse_args_with(all).unwrap()
        };
        match pred {
            syn::Meta::Path(path) => on.has(&Atom::new(&names(path), None)),
            syn::Meta::NameValue(one) => {
                let syn::Expr::Lit(value) = &one.value else {
                    panic!("a value")
                };
                let syn::Lit::Str(value) = &value.lit else {
                    panic!("a text")
                };
                on.has(&Atom::new(&names(&one.path), Some(&value.value())))
            }
            syn::Meta::List(list) if list.path.is_ident("all") => {
                read(list).iter().all(|one| holds(one, on))
            }
            syn::Meta::List(list) if list.path.is_ident("any") => {
                read(list).iter().any(|one| holds(one, on))
            }
            syn::Meta::List(list) => !holds(&read(list)[0], on),
        }
    }

    fn names(path: &syn::Path) -> String {
        path.get_ident().unwrap().to_string()
    }

    /// Removes from Rust what a configuration removes, as rustc does.
    struct CfgRemover<'a>(&'a CfgSet);

    impl CfgRemover<'_> {
        fn is_enabled(&self, attrs: &mut Vec<syn::Attribute>) -> bool {
            let mut is_enabled = true;
            attrs.retain(|attr| {
                let is_cfg = attr.path().is_ident("cfg");
                if is_cfg {
                    is_enabled &= holds(&attr.parse_args().unwrap(), self.0);
                }
                !is_cfg
            });
            is_enabled
        }

        fn has_item(&self, item: &mut syn::Item) -> bool {
            self.is_enabled(match item {
                syn::Item::Const(item) => &mut item.attrs,
                syn::Item::Fn(item) => &mut item.attrs,
                syn::Item::Impl(item) => &mut item.attrs,
                syn::Item::Mod(item) => &mut item.attrs,
                syn::Item::Struct(item) => &mut item.attrs,
                syn::Item::Trait(item) => &mut item.attrs,
                syn::Item::Use(item) => &mut item.attrs,
                _ => panic!("an item that none of the programs has"),
            })
        }

        fn has_stmt(&self, stmt: &mut syn::Stmt) -> bool {
            self.is_enabled(match stmt {
                syn::Stmt::Local(local) => &mut local.attrs,
                syn::Stmt::Item(item) => return self.has_item(item),
                syn::Stmt::Macro(mac) => &mut mac.attrs,
                syn::Stmt::Expr(expr, _) => match expr {
                    syn::Expr::Block(expr) => &mut expr.attrs,
                    syn::Expr::Return(expr) => &mut expr.attrs,
                    syn::Expr::Binary(expr) => &mut expr.attrs,
                    _ => return true,
                },
            })
        }
    }

    impl VisitMut for CfgRemover<'_> {
        fn visit_file_mut(&mut self, file: &mut syn::File) {
            file.items.retain_mut(|item| self.has_item(item));
            visit_mut::visit_file_mut(self, file);
        }

        fn visit_item_mod_mut(&mut self, item: &mut syn::ItemMod) {
            if let Some((_, items)) = &mut item.content {
                items.retain_mut(|item| self.has_item(item));
            }
            visit_mut::visit_item_mod_mut(self, item);
        }

        fn visit_item_impl_mut(&mut self, item: &mut syn::ItemImpl) {
            item.items.retain_mut(|one| match one {
                syn::ImplItem::Fn(method) => self.is_enabled(&mut method.attrs),
                _ => panic!("a member that none of the programs has"),
            });
            visit_mut::visit_item_impl_mut(self, item);
        }

        fn visit_block_mut(&mut self, block: &mut syn::Block) {
            block.stmts.retain_mut(|stmt| self.has_stmt(stmt));
            visit_mut::visit_block_mut(self, block);
        }

        fn visit_expr_match_mut(&mut self, expr: &mut syn::ExprMatch) {
            expr.arms.retain_mut(|arm| self.is_enabled(&mut arm.attrs));
            visit_mut::visit_expr_match_mut(self, expr);
        }
    }

    /// The Rust as rustc sees it in one configuration, without formatting differences.
    fn expand_cfg(rust: &str, on: &CfgSet) -> String {
        let mut file = syn::parse_file(rust).unwrap_or_else(|error| panic!("{error}\n{rust}"));
        CfgRemover(on).visit_file_mut(&mut file);
        quote::quote!(#file).to_string()
    }

    // ---- programs whose every configuration rustc accepts ----

    /// Exactly one predicate of each pair is true.
    const PAIRS: [(&str, &str); 6] = [
        ("unix", "not(unix)"),
        ("windows", "not(windows)"),
        ("test", "not(test)"),
        ("feature = \"a\"", "not(feature = \"a\")"),
        (
            "all(unix, feature = \"a\")",
            "not(all(unix, feature = \"a\"))",
        ),
        ("any(windows, test)", "not(any(test, windows))"),
    ];

    const BASE: &str = "#[effect]
pub trait Log { fn put(&mut self, n: u64); }
#[effect]
pub trait Clk { fn now(&self) -> u64; }
pub mod quiet { pub fn run() -> u64 { 1 } #[linear] pub struct Token { pub id: u64 } pub trait Drop {} }
pub mod loud { pub fn run() -> u64 with { Console } { println!(\"x\"); 2 } pub struct Token { pub id: u64 } }
pub mod port { use crate::Log; pub fn run() -> u64 with { mut Log } { Log::put(1); 3 } }
pub mod clock { use crate::Clk; pub fn run() -> u64 with { Clk } { Clk::now() } }";

    const MODULES: [&str; 4] = ["quiet", "loud", "port", "clock"];

    struct Dice(u64);

    impl Dice {
        fn roll(&mut self, sides: usize) -> usize {
            self.0 = self
                .0
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            (self.0 >> 33) as usize % sides
        }

        fn of<T: Copy>(&mut self, all: &[T]) -> T {
            all[self.roll(all.len())]
        }

        /// Two mutually exclusive alternatives, in random order.
        fn either(&mut self, one: Vec<Node>, other: Vec<Node>) -> [Node; 2] {
            let (a, b) = self.of(&PAIRS);
            let mut both = [Node::Where(a, one), Node::Where(b, other)];
            if self.roll(2) == 0 {
                both.reverse();
            }
            both
        }

        fn effects(&mut self) -> &'static str {
            // Mostly every effect that may be needed: an error would hide how the Rust is
            // generated.
            match self.roll(12) {
                0 => "",
                1 => " with { mut Log }",
                2 => " with { Clk, Console }",
                _ => " with { mut Log, Clk, Console }",
            }
        }
    }

    /// A function body that uses the result of a call in different forms.
    fn body(dice: &mut Dice, call: &str) -> Vec<Node> {
        let other = format!("{}::run()", dice.of(&MODULES));
        let mut out = Vec::new();
        match dice.roll(6) {
            0 => {
                out.extend(dice.either(
                    vec![text(format!("let n = {call};"))],
                    vec![text(format!("let n = {other};"))],
                ));
                out.push(text("n"));
            }
            1 => {
                out.push(text("match 1u64 {"));
                out.extend(dice.either(
                    vec![text(format!("1 => {call},"))],
                    vec![text(format!("1 => {other},"))],
                ));
                out.push(text("_ => 0,\n}"));
            }
            2 => {
                out.push(text("let mut n = 0;"));
                let one = vec![text(format!("{{ n += {call}; }}"))];
                let inner = vec![text(format!("{{ n += {other}; }}"))];
                out.push(Node::Where(dice.of(&PAIRS).0, one));
                out.push(Node::Where(dice.of(&PAIRS).1, inner));
                out.push(text("n"));
            }
            3 => {
                let uses: Vec<Vec<Node>> = (0..2)
                    .map(|_| vec![text(format!("use {}::run;", dice.of(&MODULES)))])
                    .collect();
                let [one, two] = <[_; 2]>::try_from(uses).ok().unwrap();
                out.extend(dice.either(one, two));
                out.push(text("run()"));
            }
            _ => out.push(text(call)),
        }
        out
    }

    fn program(dice: &mut Dice) -> Vec<Node> {
        let mut out = vec![text(BASE)];
        let (one, two) = (dice.of(&MODULES), dice.of(&MODULES));
        let brings = |how: &str| {
            let of = |module: &str| vec![text(how.replace('@', module))];
            (of(one), of(two))
        };
        let (how, call) = dice.of(&[
            ("use @::run;", "run()"),
            ("use @::*;", "run()"),
            ("use @ as imp;", "imp::run()"),
            (
                "mod imp { use crate::*; pub fn go() -> u64 with { mut Log, Clk, Console } { crate::@::run() } }",
                "imp::go()",
            ),
        ]);
        let (one, two) = brings(how);
        out.extend(dice.either(one, two));
        for nth in 0..=dice.roll(3) {
            let mut all = vec![text(format!("pub fn f{nth}() -> u64{} {{", dice.effects()))];
            all.extend(body(dice, call));
            all.push(text("}"));
            match dice.roll(4) {
                0 => out.push(Node::Where(dice.of(&PAIRS).1, all)),
                _ => out.extend(all),
            }
        }
        if dice.roll(2) == 0 {
            let [one, two] = ["quiet", "loud"].map(|of| vec![text(format!("use {of}::Token;"))]);
            out.extend(dice.either(one, two));
            let use_of = dice.of(&[
                "pub fn take(t: Token) -> u64 { let Token { id } = t; id }",
                "pub fn read(t: &Token) -> u64 { t.id }",
                "pub fn pass(t: Token) -> Token { t }",
            ]);
            out.push(text(use_of));
        }
        if dice.roll(2) == 0 {
            out.push(text("pub struct S { pub n: u64 }\nimpl S {"));
            let [one, two] = [(); 2].map(|()| {
                vec![text(dice.of(&[
                    "pub fn go(&self) -> u64 { self.n }",
                    "pub fn go(&self) -> u64 with { Console } { println!(\"s\"); self.n }",
                    "pub fn go(&self) -> u64 with { mut Log } { Log::put(1); self.n }",
                ]))]
            });
            out.extend(dice.either(one, two));
            let effects = dice.effects();
            out.push(text(format!(
                "}}\npub fn on(s: &S) -> u64{effects} {{ s.go() }}"
            )));
        }
        out.push(text("fn main() {}"));
        out
    }

    /// Every configuration of these programs: a target, a feature, and `test` or not.
    fn all_configurations() -> Vec<CfgSet> {
        let mut out = Vec::new();
        for target in [Some("unix"), Some("windows"), None] {
            for bits in 0..4 {
                let target = target.map(|name| Atom::new(name, None));
                let a = (bits & 1 == 1).then(|| Atom::new("feature", Some("a")));
                let test = (bits & 2 == 2).then(|| Atom::new("test", None));
                out.push(target.into_iter().chain(a).chain(test).collect());
            }
        }
        out
    }

    fn errors(judged: &CheckResult) -> BTreeSet<(usize, String)> {
        let errors = judged.diagnostics.iter().filter(|one| one.is_error());
        errors.map(|one| (one.line, one.code.to_string())).collect()
    }

    /// The outcome for one random program.
    #[derive(PartialEq)]
    enum Outcome {
        /// The generated Rust is correct in every configuration.
        Lowered,
        /// Some configuration has an error.
        Rejected,
        /// No single Rust source is correct for every configuration.
        Conflict,
    }

    fn compared(seed: u64) -> Outcome {
        let nodes = program(&mut Dice(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15)));
        let mut whole = String::new();
        write(&nodes, None, true, &mut whole);
        let alone = all_configurations().into_iter().map(|on| {
            let mut text = String::new();
            write(&nodes, Some(&on), true, &mut text);
            let (program, judged) = judged(&text);
            (on, program, judged)
        });
        let alone: Vec<_> = alone.collect();
        let right: BTreeSet<_> = alone.iter().flat_map(|(_, _, one)| errors(one)).collect();

        let (program, judged) = judged(&whole);
        let mut diagnostics = errors(&judged);
        assert!(judged.coverage.excluded.is_empty(), "seed {seed}:\n{whole}");
        if right.is_empty() && !diagnostics.is_empty() {
            diagnostics.retain(|(_, code)| *code != RsfxCode::E0105.as_str());
            assert!(
                diagnostics.is_empty(),
                "seed {seed}: {diagnostics:?}\n{whole}"
            );
            return Outcome::Conflict;
        }
        assert_eq!(diagnostics, right, "seed {seed}:\n{whole}");
        if !right.is_empty() {
            return Outcome::Rejected;
        }
        let rust = lower_to_rust(&program, &judged.changes).code;
        for (on, program, judged) in &alone {
            let own = lower_to_rust(program, &judged.changes).code;
            assert_eq!(
                expand_cfg(&rust, on),
                expand_cfg(&own, on),
                "seed {seed}, on {on:?}:\n{whole}\nlowered to\n{rust}"
            );
        }
        Outcome::Lowered
    }

    #[test]
    fn merged_checking_and_lowering_match_each_configuration_alone() {
        const PROGRAMS: u64 = 96;
        const THREADS: u64 = 8;
        let all: Vec<Outcome> = std::thread::scope(|scope| {
            let part = |first| (first..PROGRAMS).step_by(THREADS as usize).map(compared);
            let parts = (0..THREADS).map(|first| scope.spawn(move || part(first).collect()));
            let parts: Vec<std::thread::ScopedJoinHandle<'_, Vec<Outcome>>> = parts.collect();
            let parts = parts.into_iter().map(|part| part.join().unwrap());
            parts.flatten().collect()
        });
        let [lowered, rejected, conflicts] =
            [Outcome::Lowered, Outcome::Rejected, Outcome::Conflict]
                .map(|outcome| all.iter().filter(|one| **one == outcome).count());
        assert!(
            lowered > 20 && rejected > 20 && conflicts > 5,
            "{lowered} lowered, {rejected} rejected, {conflicts} conflicts"
        );
    }
}
