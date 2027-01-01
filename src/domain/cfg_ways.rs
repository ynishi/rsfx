//! Enumerates the configurations of a program: the combinations of `#[cfg(..)]` predicate values
//! that are possible.
//!
//! ```text
//! the targets of rustc    unix           windows        neither       those that differ in the
//!                                                                      predicates of the program
//!         x               each other predicate set and unset: `feature = "a"`, `test`, ..
//!         =               the configurations of the program
//! ```
//!
//! Excluded are only the configurations that rustc is known to reject from the source text alone:
//! one that contains a `compile_error!`, one with a duplicate definition in one namespace, and one
//! that enables a feature without the features that the manifest enables with it. If a name is
//! defined twice and rsfx does not know the namespace of one definition, the configuration has a
//! [`SuspectedError`]: `use log::Entry;` beside a `struct Entry;`.
//!
//! If there are more configurations than requested, the result is a subset that covers every
//! satisfiable combination of values of every three predicates, and every piece of code at least
//! once. That a combination is unsatisfiable is proved, not inferred from a failed search: see
//! [`crate::domain::cfg_solve`]. If the search would take too long, the result says so ([`PartialCoverage`]).
//!
//! The predicates, the `compile_error!`s and the definitions are those of the expanded program
//! ([`Configured::expanded`]), so a `#[cfg(..)]` that a macro of the program generates counts like a
//! written one. For a macro call in a function body or in a contract, the predicates in its expansion
//! are collected, and for one in a body, those in its arguments, whatever the macro does with them.
//! A `compile_error!` in arguments counts only if the macro is certain to compile it, one of the
//! standard library: a configuration too many is only checked in vain, and one too few hides errors.

use std::cell::LazyCell;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::rc::Rc;

use quote::quote;
use serde::Serialize;
use syn::spanned::Spanned;
use syn::visit::{self, Visit};

use crate::domain::ast::{FnDecl, ImplBlock, Item, Program, Visibility};
use crate::domain::body::parse_body;
use crate::domain::cfg::{Atom, CfgSet, Pred};
use crate::domain::cfg_args;
use crate::domain::cfg_solve::{Lit, SolveResult, Solver};
use crate::domain::cfg_strip::{self, CfgRanges};
use crate::domain::changes::in_impl;
use crate::domain::macros::{BodyCall, Configured, Definition, MacroKind, Macros, macro_names};
use crate::domain::std_effects::std_effect;
use crate::domain::symbols::{Imports, is_std, is_within, names_of, parent, seen_in, submodule};
use crate::domain::targets::{TARGETS, Target};
use crate::domain::word::{Word, is_name, text_key};

/// The information from the package manifest about a program in the package.
#[derive(Debug, Clone, Default)]
pub struct Package {
    /// The features that each feature enables, directly or transitively.
    pub implies: BTreeMap<String, BTreeSet<String>>,
    /// The crate names of the dependencies, as used in code (`None`: there is no manifest).
    pub crates: Option<BTreeSet<String>>,
}

/// The configurations of a program.
#[derive(Debug, Default)]
pub struct Configurations {
    /// The configurations. Empty if rustc rejects all of them.
    pub all: Vec<Configuration>,
    /// Set if `all` does not contain every configuration.
    pub part: Option<PartialCoverage>,
    /// The duplicate definitions for which configurations were excluded.
    pub duplicates: Vec<Duplicate>,
    /// The file and line of the first `compile_error!`.
    pub compile_error: Option<(Option<String>, usize)>,
    /// Every option that a `#[cfg(..)]` of the program tests: the configurations tell the value of
    /// no other.
    pub options: BTreeSet<Atom>,
}

/// One configuration of a program.
#[derive(Debug, Clone)]
pub struct Configuration {
    /// The sets of enabled options. There is more than one if every `#[cfg(..)]` of the program has
    /// the same value in all of them.
    pub on: Vec<CfgSet>,
    pub doubt: Option<SuspectedError>,
}

/// Describes a partial selection of the configurations.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct PartialCoverage {
    /// An upper bound of the number of configurations (`None`: the number overflows).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub of_at_most: Option<u64>,
    /// Whether the selection covers every satisfiable combination of values of every three
    /// predicates, and every piece of code that some configuration contains.
    pub every_three: bool,
}

/// Why a configuration is probably invalid. rustc would know for certain; rsfx does not.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SuspectedError {
    pub name: String,
    pub why: Why,
    pub file: Option<String>,
    pub line: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Why {
    /// The name is defined more than once.
    #[serde(rename = "twice")]
    Duplicate,
    /// The name is unresolved here and resolves in another configuration.
    #[serde(rename = "missing")]
    Unresolved,
}

/// A duplicate definition that makes some configurations invalid.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Duplicate {
    pub name: String,
    pub file: Option<String>,
    pub line: usize,
    /// The condition under which the name is defined twice (`None`: in every configuration).
    pub condition: Option<String>,
}

/// The configurations of a program: all of them, or a subset if there are more than `most`. In a
/// package, an enabled feature implies the features that it enables. `None`: the program has no
/// `#[cfg(..)]`. `whole` is the program without a configuration.
pub fn configurations(
    whole: &Configured<'_>,
    package: &Package,
    most: usize,
) -> Option<Configurations> {
    let mut declarations = Declarations::default();
    declarations.collect(&whole.expanded, "", None, &Pred::All(Vec::new()));
    let mut collected = Collected::of(whole);
    for (module, (file, all)) in &declarations.0 {
        collected.add_pairs(all, module, file.as_deref());
    }
    if collected.preds.iter().all(Pred::is_none) {
        return None;
    }
    let config_space = ConfigSpace::new(&collected, &declarations, package);
    let (all, part) = config_space.choose(most);
    let doubt = |on: &[CfgSet]| on.first().and_then(|on| config_space.doubt(on));
    let all: Vec<Configuration> = all
        .into_iter()
        .map(|on| Configuration {
            doubt: doubt(&on),
            on,
        })
        .collect();
    Some(Configurations {
        options: config_space.atoms.iter().cloned().collect(),
        duplicates: config_space.duplicates(&all),
        compile_error: collected
            .compile_errors
            .into_iter()
            .next()
            .map(|(_, file, line)| (file, line)),
        all,
        part,
    })
}

/// Whether a program has any `#[cfg(..)]` or `compile_error!`.
pub fn has_cfg(program: &Program) -> bool {
    let collected = Collected::of(&Configured::of(program, None));
    !collected.preds.iter().all(Pred::is_none) || !collected.compile_errors.is_empty()
}

/// Describes how the configurations in `these` differ from those in `those`: one or two literals
/// that all of `these` satisfy and none of `those` does, or else every literal of the first of
/// `these`. `None`: one of the two lists is empty.
pub fn distinguishing_condition(these: &[&CfgSet], those: &[&CfgSet]) -> Option<String> {
    let first = these.first().filter(|_| !those.is_empty())?;
    let atoms: BTreeSet<&Atom> = these.iter().chain(those).flat_map(|on| on.iter()).collect();
    let all: Vec<(&Atom, bool)> = [true, false]
        .into_iter()
        .flat_map(|is| atoms.iter().map(move |atom| (*atom, is)))
        .collect();
    let has = |on: &CfgSet, (atom, is): (&Atom, bool)| on.has(atom) == is;
    let of_these = |one: &(&Atom, bool)| these.iter().all(|on| has(on, *one));
    let write = |(atom, is): (&Atom, bool)| match is {
        true => format!("`{atom}`"),
        false => format!("`not({atom})`"),
    };
    let none_of_those = |parts: &[(&Atom, bool)]| {
        !those
            .iter()
            .any(|on| parts.iter().all(|part| has(on, *part)))
    };
    let common: Vec<(&Atom, bool)> = all.iter().copied().filter(of_these).collect();
    if let Some(one) = common.iter().find(|one| none_of_those(&[**one])) {
        return Some(format!("where {}", write(*one)));
    }
    for (at, one) in common.iter().enumerate() {
        let other = common[at + 1..]
            .iter()
            .find(|other| none_of_those(&[*one, **other]));
        if let Some(other) = other {
            return Some(format!("where {} and {}", write(*one), write(*other)));
        }
    }
    let first: Vec<String> = all
        .into_iter()
        .filter(|one| has(first, *one))
        .map(write)
        .collect();
    Some(format!("for example, where {}", first.join(" and ")))
}

// ---- collecting predicates and duplicate definitions ----

/// The `#[cfg(..)]` predicates of a program, each combined with the enclosing ones, and the things
/// that cannot be present in a valid configuration.
#[derive(Default)]
struct Collected {
    preds: BTreeSet<Pred>,
    pairs: Vec<NamePair>,
    /// The `compile_error!`s: the predicate, file, and line of each.
    compile_errors: Vec<(Pred, Option<String>, usize)>,
}

/// Two definitions of one name in one scope.
struct NamePair {
    name: String,
    both: [(Pred, Binding); 2],
    module: String,
    file: Option<String>,
    line: usize,
}

impl Collected {
    fn of(whole: &Configured<'_>) -> Self {
        let mut collected = Self::default();
        let program = &whole.expanded;
        let always = Pred::All(Vec::new());
        collect_program(program, "", None, &always, &whole.macros, &mut collected);
        collected
    }

    /// Records the pairs of definitions of one name in one scope.
    fn add_pairs(&mut self, all: &[Def], module: &str, file: Option<&str>) {
        let mut by_name: BTreeMap<&Word, Vec<&Def>> = BTreeMap::new();
        for def in all {
            by_name.entry(&def.name).or_default().push(def);
        }
        for (name, all) in by_name {
            for (at, one) in all.iter().enumerate() {
                // rustc reports a duplicate that no `#[cfg(..)]` separates.
                let others = all[at + 1..].iter().filter(|other| other.cfg != one.cfg);
                self.pairs.extend(others.map(|other| NamePair {
                    name: name.written().to_string(),
                    both: [one, other].map(|def| (def.cfg.clone(), def.binding.clone())),
                    module: module.to_string(),
                    file: file.map(str::to_string),
                    line: other.line,
                }));
            }
        }
    }
}

/// The `#[cfg(..)]`s in a piece of Rust source, with its location.
struct SourceText<'a> {
    /// The source, if the `#[cfg(..)]`s in the arguments of its macro calls are evaluated.
    with_args: Option<&'a str>,
    cfg_ranges: CfgRanges,
    enclosing: &'a Pred,
    module: &'a str,
    file: Option<&'a str>,
    /// The line on which the text starts.
    first: usize,
}

impl SourceText<'_> {
    /// The predicate of a node, combined with the enclosing ones.
    fn pred(&self, node: &impl Spanned) -> Pred {
        self.pred_with(node, &[])
    }

    /// The predicate of a node in the arguments of a macro call, where the ranges `in_args` are.
    fn pred_with(&self, node: &impl Spanned, in_args: &[(Range<usize>, Pred)]) -> Pred {
        let at = node.span().byte_range();
        let within = self
            .cfg_ranges
            .iter()
            .chain(in_args)
            .filter(|(range, _)| range.start <= at.start && at.end <= range.end);
        within.fold(self.enclosing.clone(), |all, (_, pred)| all.and(pred))
    }

    fn line(&self, node: &impl Spanned) -> usize {
        self.first + node.span().start().line - 1
    }

    /// Records every `#[cfg(..)]` in the text.
    fn collect_cfgs(&self, collected: &mut Collected) {
        for (_, _, pred) in cfg_strip::nested(&self.cfg_ranges) {
            collected.preds.insert(self.enclosing.and(&pred));
        }
    }
}

fn collect_program(
    program: &Program,
    module: &str,
    within: Option<&str>,
    enclosing: &Pred,
    macros: &Macros,
    collected: &mut Collected,
) {
    let file = program.file.as_deref().or(within);
    let enclosing = &enclosing.and(&cfg_strip::of_module(program));
    for item in &program.items {
        let own = &enclosing.and(&cfg_strip::of_item(item));
        collected.preds.insert(own.clone());
        let is_struct = matches!(item, Item::LinearStruct(..) | Item::EffectStruct(_));
        let raw = |raw: &str, first: usize, enclosing: &Pred, collected: &mut Collected| {
            let text = SourceText {
                with_args: (!is_struct).then_some(raw),
                cfg_ranges: cfg_strip::in_items(raw),
                enclosing,
                module,
                file,
                first,
            };
            text.collect_cfgs(collected);
            if let Ok(file) = syn::parse_file(raw) {
                let mut visitor = ConflictVisitor::new(&text, macros, collected);
                visitor.visit_file(&file);
            }
        };
        match item {
            Item::Function(func) => collect_fn(func, own, module, file, macros, collected),
            Item::ModInline { name, program, .. } => {
                let module = submodule(module, name.key());
                collect_program(program, &module, file, own, macros, collected);
            }
            Item::LinearStruct(decl, _) | Item::EffectStruct(decl) => {
                raw(&decl.raw_struct, decl.span.line, enclosing, collected);
            }
            Item::EffectTrait(decl) => {
                raw(&decl.raw_trait, decl.span.line, enclosing, collected);
            }
            Item::RawRust { text, span, .. } => raw(text, span.line, enclosing, collected),
            Item::ImplBlock(block) => {
                for method in &block.methods {
                    let own = &own.and(&Pred::of_text(&method.attr_text()));
                    collected.preds.insert(own.clone());
                    collect_fn(method, own, module, file, macros, collected);
                }
                for member in &block.raw_items {
                    raw(&in_impl(&member.text), member.span.line, own, collected);
                }
            }
            Item::EffectAlias(_) | Item::ModDecl { .. } => {}
        }
    }
}

fn collect_fn(
    func: &FnDecl,
    enclosing: &Pred,
    module: &str,
    file: Option<&str>,
    macros: &Macros,
    collected: &mut Collected,
) {
    let text = |cfg_ranges, first| SourceText {
        with_args: None,
        cfg_ranges,
        enclosing,
        module,
        file,
        first,
    };
    for cfg_ranges in cfg_strip::in_head(func) {
        text(cfg_ranges, func.head_span.line).collect_cfgs(collected);
    }
    // Of a contract, only the expansions of its macro calls are stripped (`cfg_strip::strip`).
    for contract in func.contracts.iter().filter(|one| one.expr.contains('!')) {
        let text = text(Vec::new(), contract.span.line);
        let expr = format!("{{ {} }}", contract.expr_without_old());
        if let Ok(body) = parse_body(&expr, 1) {
            ConflictVisitor::new(&text, macros, collected).visit_block(&body.block);
        }
    }
    let text = SourceText {
        with_args: Some(&func.body),
        ..text(cfg_strip::in_body(&func.body), func.body_span.line)
    };
    text.collect_cfgs(collected);
    // A macro call may expand to a `#[cfg(..)]`.
    if (func.body.contains("cfg") || func.body.contains('!'))
        && let Ok(body) = parse_body(&func.body, 1)
    {
        ConflictVisitor::new(&text, macros, collected).visit_block(&body.block);
    }
}

/// Visits Rust syntax to find `compile_error!`s, duplicate definitions, and the predicates in the
/// expansions of the macro calls in bodies.
struct ConflictVisitor<'a> {
    text: &'a SourceText<'a>,
    macros: &'a Macros,
    /// The `macro_rules!`s visited so far, and those that the calls visited so far generate.
    local: Vec<Rc<Definition>>,
    collected: &'a mut Collected,
}

impl<'a> ConflictVisitor<'a> {
    fn new(text: &'a SourceText<'a>, macros: &'a Macros, collected: &'a mut Collected) -> Self {
        Self {
            text,
            macros,
            local: Vec::new(),
            collected,
        }
    }

    fn add_scope(&mut self, all: &[Def]) {
        self.collected
            .add_pairs(all, self.text.module, self.text.file);
    }

    /// Records the predicates in the arguments of a call in the position of an expression, a
    /// statement or a pattern, and the `compile_error!`s that are compiled with them.
    fn args(&mut self, mac: &syn::Macro) {
        let Some(source) = self.text.with_args else {
            return;
        };
        let in_args = cfg_args::in_args(source, mac);
        let enclosing = self.text.pred(mac);
        let preds = cfg_strip::nested(&in_args).map(|(_, _, pred)| enclosing.and(&pred));
        self.collected.preds.extend(preds);
        let defined = LazyCell::new(|| macro_names(mac.tokens.clone()));
        let is_standard = |inner: &syn::Macro| {
            let call = BodyCall {
                path: &names_of(&inner.path),
                args: &inner.tokens,
                module: self.text.module,
                local: &self.local,
            };
            matches!(self.macros.kind_of(&call, &defined), MacroKind::Standard)
        };
        for error in cfg_args::compile_errors(mac, &is_standard) {
            let pred = self.text.pred_with(&error, &in_args);
            let file = self.text.file.map(str::to_string);
            let line = self.text.line(&error);
            self.collected.compile_errors.push((pred, file, line));
        }
    }
}

impl<'ast> Visit<'ast> for ConflictVisitor<'_> {
    fn visit_expr_macro(&mut self, node: &'ast syn::ExprMacro) {
        self.args(&node.mac);
        visit::visit_expr_macro(self, node);
    }

    fn visit_stmt_macro(&mut self, node: &'ast syn::StmtMacro) {
        self.args(&node.mac);
        visit::visit_stmt_macro(self, node);
    }

    fn visit_macro(&mut self, mac: &'ast syn::Macro) {
        if is_name(&mac.path, "compile_error") {
            let (pred, line) = (self.text.pred(mac), self.text.line(mac));
            let file = self.text.file.map(str::to_string);
            self.collected.compile_errors.push((pred, file, line));
            return;
        }
        let mut expanded = self.macros.cfgs_in_call(mac, &self.local);
        if !expanded.preds.is_empty() {
            let enclosing = self.text.pred(mac);
            let all = expanded.preds.iter().map(|pred| enclosing.and(pred));
            self.collected.preds.extend(all);
        }
        self.local.append(&mut expanded.defines);
    }

    fn visit_item_macro(&mut self, item: &'ast syn::ItemMacro) {
        match &item.ident {
            Some(name) => {
                let definition = Definition::in_body(name, &item.mac.tokens);
                self.local.push(Rc::new(definition));
            }
            None => visit::visit_item_macro(self, item),
        }
    }

    fn visit_block(&mut self, block: &'ast syn::Block) {
        let items = block.stmts.iter().filter_map(|stmt| match stmt {
            syn::Stmt::Item(item) => Some(item),
            _ => None,
        });
        let all: Vec<Def> = items.flat_map(|item| defs(item, self.text)).collect();
        self.add_scope(&all);
        visit::visit_block(self, block);
    }

    fn visit_fields_named(&mut self, fields: &'ast syn::FieldsNamed) {
        let all = fields.named.iter().filter_map(|field| {
            Some(Def {
                name: Word::of(field.ident.as_ref()?),
                binding: Binding::Namespaces(VALUE),
                visible_in: String::new(),
                cfg: self.text.pred(field),
                line: self.text.line(field),
            })
        });
        self.add_scope(&all.collect::<Vec<_>>());
        visit::visit_fields_named(self, fields);
    }

    fn visit_item_enum(&mut self, item: &'ast syn::ItemEnum) {
        let all = item.variants.iter().map(|variant| Def {
            name: Word::of(&variant.ident),
            binding: Binding::Namespaces(TYPE),
            visible_in: String::new(),
            cfg: self.text.pred(variant),
            line: self.text.line(variant),
        });
        self.add_scope(&all.collect::<Vec<_>>());
        visit::visit_item_enum(self, item);
    }
}

// ---- names ----

/// Namespaces.
const TYPE: u8 = 1;
const VALUE: u8 = 2;

/// What a name is bound to.
#[derive(Debug, Clone)]
enum Binding {
    /// An item in these namespaces.
    Namespaces(u8),
    /// The target of a `use` of this path.
    Use(Vec<Word>),
}

/// One definition of a name in a module, a block, a struct, or an `impl`.
struct Def {
    name: Word,
    binding: Binding,
    /// The module in which the definition is visible, including its submodules.
    visible_in: String,
    cfg: Pred,
    line: usize,
}

/// The definitions of each module, with its file.
#[derive(Default)]
struct Declarations(BTreeMap<String, (Option<String>, Vec<Def>)>);

impl Declarations {
    fn collect(&mut self, program: &Program, module: &str, within: Option<&str>, enclosing: &Pred) {
        let file = program.file.as_deref().or(within);
        let enclosing = &enclosing.and(&cfg_strip::of_module(program));
        let mut all = Vec::new();
        for item in &program.items {
            let own = &enclosing.and(&cfg_strip::of_item(item));
            let mut raw = |raw: &str, first: usize| {
                let text = SourceText {
                    with_args: None,
                    cfg_ranges: cfg_strip::in_items(raw),
                    enclosing,
                    module,
                    file,
                    first,
                };
                // Parse errors are reported elsewhere.
                let items = syn::parse_file(raw).map(|file| file.items);
                all.extend(items.iter().flatten().flat_map(|item| defs(item, &text)));
            };
            match item {
                Item::LinearStruct(decl, _) | Item::EffectStruct(decl) => {
                    raw(&decl.raw_struct, decl.span.line);
                }
                Item::EffectTrait(decl) => raw(&decl.raw_trait, decl.span.line),
                Item::RawRust { text, span, .. } => raw(text, span.line),
                Item::Function(func) => all.push(Def {
                    name: func.name.clone(),
                    binding: Binding::Namespaces(VALUE),
                    visible_in: visibility_module(&func.visibility, module),
                    cfg: own.clone(),
                    line: func.span.line,
                }),
                Item::ModInline {
                    name,
                    span,
                    program,
                    visibility,
                    ..
                } => {
                    all.push(Def {
                        name: name.clone(),
                        binding: Binding::Namespaces(TYPE),
                        visible_in: visibility_module(visibility, module),
                        cfg: own.clone(),
                        line: span.line,
                    });
                    self.collect(program, &submodule(module, name.key()), file, own);
                }
                Item::ModDecl {
                    name,
                    span,
                    visibility,
                    ..
                } => all.push(Def {
                    name: name.clone(),
                    binding: Binding::Namespaces(TYPE),
                    visible_in: visibility_module(visibility, module),
                    cfg: own.clone(),
                    line: span.line,
                }),
                Item::ImplBlock(block) => {
                    let head = syn::parse_str::<syn::ItemImpl>(&format!("{} {{}}", block.header));
                    let methods = block.methods.iter().map(|method| {
                        let own = own.and(&Pred::of_text(&method.attr_text()));
                        (method.name.clone(), own, method.span.line)
                    });
                    let expanded = expanded_methods(block, own, module, file);
                    if let Ok(head) = head {
                        let methods = methods.chain(expanded);
                        all.extend(impl_defs(&head, methods, own, block.span.line));
                    }
                }
                Item::EffectAlias(_) => {}
            }
        }
        // Two modules with one path coexist only in a configuration that has both, which the parent
        // module records as a duplicate.
        let known = self.0.entry(module.to_string()).or_default();
        known.0 = file.map(str::to_string);
        known.1.append(&mut all);
    }

    /// The predicates under which the two definitions coexist in one namespace: certainly, and
    /// probably, judging by naming conventions.
    fn coexist(&self, pair: &NamePair) -> (Pred, Pred) {
        const STEPS: usize = 8;
        let [one, other] = &pair.both;
        let within = |kind: u8| {
            [one, other].map(|(_, binding)| self.presence(binding, &pair.module, kind, STEPS))
        };
        let kinds = [TYPE, VALUE].map(within);
        let both = |parts: Vec<Pred>| {
            all_of([vec![one.0.clone(), other.0.clone(), any_of(parts)]].concat())
        };
        let known = kinds
            .iter()
            .map(|[one, other]| all_of(vec![one.known.clone(), other.known.clone()]));
        let surely = both(known.collect());
        let likely = kinds.iter().map(|two| {
            let one =
                |presence: &Presence| any_of(vec![presence.known.clone(), presence.likely.clone()]);
            all_of(two.iter().map(one).collect())
        });
        let likely = both(likely.collect());
        (
            surely.clone(),
            all_of(vec![likely, Pred::Not(Box::new(surely))]),
        )
    }

    /// Under which predicates a binding of `module` is in a namespace.
    fn presence(&self, binding: &Binding, module: &str, kind: u8, steps: usize) -> Presence {
        let path = match binding {
            Binding::Namespaces(kinds) => return Presence::known(kinds & kind != 0),
            Binding::Use(path) => path,
        };
        let from = module;
        let mut module = module.to_string();
        let mut rest = path.as_slice();
        while let [first, behind @ ..] = rest
            && !behind.is_empty()
        {
            module = match first.key() {
                "crate" => String::new(),
                "self" => module,
                "super" => parent(&module).to_string(),
                _ => submodule(&module, first.key()),
            };
            rest = behind;
        }
        let ([name], Some((_, all))) = (rest, self.0.get(&module)) else {
            return Presence::external(path, kind);
        };
        // A `use` cannot import an item that is not visible here.
        let is_it = |def: &&Def| def.name == *name && is_within(from, &def.visible_in);
        let mut all = all.iter().filter(is_it).peekable();
        // A glob import or a macro provides the name.
        if all.peek().is_none() || steps == 0 {
            return Presence::external(path, kind);
        }
        let (known, likely) = all
            .map(|def| {
                let one = self.presence(&def.binding, &module, kind, steps - 1);
                let guarded = |pred| all_of(vec![def.cfg.clone(), pred]);
                (guarded(one.known), guarded(one.likely))
            })
            .unzip();
        Presence {
            known: any_of(known),
            likely: any_of(likely),
        }
    }
}

/// The conjunction, without operands that are trivially true.
fn all_of(parts: Vec<Pred>) -> Pred {
    if parts.iter().any(Pred::is_never) {
        return Pred::Any(Vec::new());
    }
    Pred::All(parts.into_iter().filter(|one| !one.is_none()).collect())
}

/// The disjunction, without operands that are `false`.
fn any_of(parts: Vec<Pred>) -> Pred {
    if parts.iter().any(Pred::is_none) {
        return Pred::All(Vec::new());
    }
    Pred::Any(parts.into_iter().filter(|one| !one.is_never()).collect())
}

/// The predicates under which something is in a namespace.
struct Presence {
    known: Pred,
    /// Judging by naming conventions.
    likely: Pred,
}

impl Presence {
    fn known(is: bool) -> Self {
        Self::both(is, false)
    }

    fn both(known: bool, likely: bool) -> Self {
        let always = |is| match is {
            true => Pred::All(Vec::new()),
            false => Pred::Any(Vec::new()),
        };
        Self {
            known: always(known),
            likely: always(likely),
        }
    }

    /// Guesses the namespace of an item that is not part of the program.
    fn external(path: &[Word], kind: u8) -> Self {
        let starts_uppercase = |name: &Word| name.key().starts_with(char::is_uppercase);
        let Some((name, before)) = path.split_last() else {
            return Self::known(false);
        };
        let known = |kinds: u8| Self::known(kinds & kind != 0);
        let likely = |kinds: u8| Self::both(false, kinds & kind != 0);
        let is_std_path = path.first().is_some_and(|first| is_std(first.key()));
        // An all-caps name is a constant; so is `std::f64::consts::E`.
        let is_all_caps =
            !name.key().contains(char::is_lowercase) && (name.key().len() > 1 || is_std_path);
        match (
            starts_uppercase(name),
            before.last().is_some_and(starts_uppercase),
        ) {
            // An enum variant.
            (true, true) => likely(TYPE | VALUE),
            (true, false) if is_all_caps => likely(VALUE),
            (true, false) if is_std_path => known(TYPE),
            (true, false) => likely(TYPE),
            // A function that rsfx knows an effect of. `std::os::unix` is a module.
            (false, _) if before.len() > 1 && before[1] != "os" && std_effect(path).is_some() => {
                known(VALUE)
            }
            // `std::fs`.
            (false, _) if is_std_path && before.len() == 1 => likely(TYPE),
            (false, _) => likely(VALUE),
        }
    }
}

/// The module in which an item of `module` with this visibility is visible.
fn visibility_module(visibility: &Visibility, module: &str) -> String {
    let public = || syn::Visibility::Public(Default::default());
    let vis = match visibility {
        Visibility::Private => syn::Visibility::Inherited,
        Visibility::Public => public(),
        // rustc rejects what syn cannot parse (`pub(a::b)`), so it counts as `pub`.
        Visibility::Restricted(_) => {
            syn::parse_str(&visibility.to_string()).unwrap_or_else(|_| public())
        }
    };
    seen_in(&vis, module)
}

fn vis_of(item: &syn::Item) -> &syn::Visibility {
    match item {
        syn::Item::Const(item) => &item.vis,
        syn::Item::Enum(item) => &item.vis,
        syn::Item::ExternCrate(item) => &item.vis,
        syn::Item::Fn(item) => &item.vis,
        syn::Item::Mod(item) => &item.vis,
        syn::Item::Static(item) => &item.vis,
        syn::Item::Struct(item) => &item.vis,
        syn::Item::Trait(item) => &item.vis,
        syn::Item::TraitAlias(item) => &item.vis,
        syn::Item::Type(item) => &item.vis,
        syn::Item::Union(item) => &item.vis,
        syn::Item::Use(item) => &item.vis,
        _ => &syn::Visibility::Inherited,
    }
}

/// The names that an item defines in its scope. `_` defines no name, and a `macro_rules!` may
/// shadow another.
fn defs(item: &syn::Item, text: &SourceText<'_>) -> Vec<Def> {
    let cfg = text.pred(item);
    let line = text.line(item);
    let seen_in = seen_in(vis_of(item), text.module);
    let one = |name: &syn::Ident, binding: Binding| {
        vec![Def {
            name: Word::of(name),
            binding,
            visible_in: seen_in.clone(),
            cfg: cfg.clone(),
            line,
        }]
    };
    let mut all = match item {
        syn::Item::Use(item) => {
            let mut uses = Imports::default();
            uses.add(&item.tree, &mut Vec::new());
            let names: BTreeMap<Word, Vec<Word>> = uses.names.into_iter().collect();
            let names = names.into_iter().map(|(name, path)| Def {
                name,
                binding: Binding::Use(path),
                visible_in: seen_in.clone(),
                cfg: cfg.clone(),
                line,
            });
            names.collect()
        }
        syn::Item::ExternCrate(item) => {
            let name = item.rename.as_ref().map_or(&item.ident, |(_, name)| name);
            one(name, Binding::Namespaces(TYPE))
        }
        syn::Item::Struct(item) => {
            let kinds = match item.fields {
                syn::Fields::Named(_) => TYPE,
                _ => TYPE | VALUE,
            };
            one(&item.ident, Binding::Namespaces(kinds))
        }
        syn::Item::Enum(item) => one(&item.ident, Binding::Namespaces(TYPE)),
        syn::Item::Union(item) => one(&item.ident, Binding::Namespaces(TYPE)),
        syn::Item::Trait(item) => one(&item.ident, Binding::Namespaces(TYPE)),
        syn::Item::TraitAlias(item) => one(&item.ident, Binding::Namespaces(TYPE)),
        syn::Item::Type(item) => one(&item.ident, Binding::Namespaces(TYPE)),
        syn::Item::Mod(item) => one(&item.ident, Binding::Namespaces(TYPE)),
        syn::Item::Const(item) => one(&item.ident, Binding::Namespaces(VALUE)),
        syn::Item::Static(item) => one(&item.ident, Binding::Namespaces(VALUE)),
        syn::Item::Fn(item) => one(&item.sig.ident, Binding::Namespaces(VALUE)),
        syn::Item::Impl(item) => {
            let methods = item.items.iter().filter_map(|one| match one {
                syn::ImplItem::Fn(method) => {
                    Some((Word::of(&method.sig.ident), text.pred(one), text.line(one)))
                }
                _ => None,
            });
            impl_defs(item, methods, &cfg, line)
        }
        _ => Vec::new(),
    };
    all.retain(|def| def.name != "_");
    all
}

/// The name, predicate and line of each method that a macro call among the members of the block
/// expanded to.
fn expanded_methods(
    block: &ImplBlock,
    enclosing: &Pred,
    module: &str,
    file: Option<&str>,
) -> Vec<(Word, Pred, usize)> {
    let mut all = Vec::new();
    let members = block.raw_items.iter();
    for member in members.filter(|member| member.expanded_from.is_some()) {
        let raw = in_impl(&member.text);
        let text = SourceText {
            with_args: None,
            cfg_ranges: cfg_strip::in_items(&raw),
            enclosing,
            module,
            file,
            first: member.span.line,
        };
        // Parse errors are reported elsewhere.
        let Ok(read) = syn::parse_str::<syn::ItemImpl>(&raw) else {
            continue;
        };
        all.extend(read.items.iter().filter_map(|one| match one {
            syn::ImplItem::Fn(method) => {
                Some((Word::of(&method.sig.ident), text.pred(one), text.line(one)))
            }
            _ => None,
        }));
    }
    all
}

/// An `impl` of a trait may appear once per header. Each inherent method may appear once across the
/// blocks with the same header.
fn impl_defs(
    head: &syn::ItemImpl,
    methods: impl Iterator<Item = (Word, Pred, usize)>,
    cfg: &Pred,
    line: usize,
) -> Vec<Def> {
    let (generics, behind) = (&head.generics, &head.generics.where_clause);
    let ty = &head.self_ty;
    if let Some((not, of, _)) = &head.trait_ {
        return vec![Def {
            name: Word::from_source(&text_key(
                &quote!(impl #generics #not #of for #ty #behind).to_string(),
            )),
            binding: Binding::Namespaces(TYPE),
            visible_in: String::new(),
            cfg: cfg.clone(),
            line,
        }];
    }
    let head = text_key(&quote!(#generics #ty #behind).to_string());
    let methods = methods.map(|(name, cfg, line)| Def {
        name: Word::from_source(&format!("{head}::{}", name.key())),
        binding: Binding::Namespaces(VALUE),
        visible_in: String::new(),
        cfg,
        line,
    });
    methods.collect()
}

// ---- selecting configurations ----

/// The space of configurations to select from.
struct ConfigSpace<'a> {
    collected: &'a Collected,
    /// The options that targets determine, followed by the free options.
    atoms: Vec<Atom>,
    /// The distinct values that the targets give to the first of these.
    target_rows: Vec<Vec<bool>>,
    /// Holds the constraints: the targets, the `compile_error!`s, and the feature implications.
    solver: Solver,
    /// The variable for each `#[cfg(..)]` predicate.
    preds: Vec<Lit>,
    /// For each pair of definitions, that they certainly conflict, and that they probably conflict.
    pairs: Vec<(Lit, Lit)>,
    likely: Vec<Pred>,
    /// True if no name is defined twice.
    no_duplicate: Lit,
    /// True if no name is probably defined twice.
    no_likely_duplicate: Lit,
}

impl<'a> ConfigSpace<'a> {
    fn new(collected: &'a Collected, declarations: &Declarations, package: &Package) -> Self {
        let mut atoms = BTreeSet::new();
        collected
            .preds
            .iter()
            .for_each(|pred| pred.atoms(&mut atoms));
        let has = |target: &Target, atom: &Atom| target.has(atom.key(), atom.value());
        let is_target_option = |atom: &Atom| TARGETS.iter().any(|target| has(target, atom));
        let (target_atoms, free): (Vec<Atom>, Vec<Atom>) =
            atoms.into_iter().partition(is_target_option);
        let mut target_rows: Vec<Vec<bool>> = Vec::new();
        for target in TARGETS {
            let row = target_atoms.iter().map(|atom| has(target, atom)).collect();
            if !target_rows.contains(&row) {
                target_rows.push(row);
            }
        }
        let atoms = [target_atoms, free].concat();
        let mut solver = Solver::new(&atoms);

        let mut targets = Vec::new();
        for row in &target_rows {
            let target = solver.new_var();
            for (at, is) in row.iter().enumerate() {
                solver.add_clause(&[target.not(), Lit::new(at, *is)]);
            }
            targets.push(target);
        }
        solver.add_clause(&targets);
        for (pred, ..) in &collected.compile_errors {
            let never = solver.encode(pred).not();
            solver.add_clause(&[never]);
        }
        let option_lit = |key: &str, value: &str| {
            let atom = Atom::new(key, Some(value));
            let at = atoms.iter().position(|one| *one == atom);
            at.map(|at| Lit::new(at, true))
        };
        // A feature enables the features that it lists.
        for (one, others) in &package.implies {
            for other in others {
                if let (Some(one), Some(other)) =
                    (option_lit("feature", one), option_lit("feature", other))
                {
                    solver.add_clause(&[one.not(), other]);
                }
            }
        }
        // Exactly one of the two panic strategies is set.
        let panics = ["unwind", "abort"].map(|value| option_lit("panic", value));
        if let [Some(unwind), Some(abort)] = panics {
            solver.add_clause(&[unwind, abort]);
            solver.add_clause(&[unwind.not(), abort.not()]);
        }

        let preds = collected
            .preds
            .iter()
            .map(|pred| solver.encode(pred))
            .collect();
        let meets: Vec<(Pred, Pred)> = collected
            .pairs
            .iter()
            .map(|pair| declarations.coexist(pair))
            .collect();
        let pairs: Vec<(Lit, Lit)> = meets
            .iter()
            .map(|(surely, likely)| (solver.encode(surely), solver.encode(likely)))
            .collect();
        let [no_duplicate, no_likely_duplicate] =
            [|two: &(Lit, Lit)| two.0, |two: &(Lit, Lit)| two.1].map(|of| {
                let all: Vec<Lit> = pairs.iter().map(of).collect();
                solver.encode_or(&all).not()
            });
        Self {
            collected,
            atoms,
            target_rows,
            solver,
            preds,
            pairs,
            likely: meets.into_iter().map(|(_, likely)| likely).collect(),
            no_duplicate,
            no_likely_duplicate,
        }
    }

    /// The number of value combinations of the options, ignoring constraints.
    fn count(&self) -> Option<u64> {
        let free = self.atoms.len() - self.target_rows.first().map_or(0, Vec::len);
        let free = 2u64.checked_pow(u32::try_from(free).ok()?)?;
        free.checked_mul(self.target_rows.len() as u64)
    }

    fn enabled(&self, values: &[bool]) -> CfgSet {
        let set = self.atoms.iter().zip(values).filter(|(_, is)| **is);
        set.map(|(atom, _)| atom.clone()).collect()
    }

    fn doubt(&self, on: &CfgSet) -> Option<SuspectedError> {
        let at = self.likely.iter().position(|likely| likely.holds(on))?;
        let pair = &self.collected.pairs[at];
        Some(SuspectedError {
            name: pair.name.clone(),
            why: Why::Duplicate,
            file: pair.file.clone(),
            line: pair.line,
        })
    }

    /// The duplicate definitions that alone make some configurations invalid, one for each name.
    fn duplicates(&self, all: &[Configuration]) -> Vec<Duplicate> {
        let those: Vec<&CfgSet> = all.iter().flat_map(|config| &config.on).collect();
        let mut seen = BTreeSet::new();
        let mut duplicates = Vec::new();
        for (pair, (surely, _)) in self.collected.pairs.iter().zip(&self.pairs) {
            let named = (&pair.module, &pair.file, &pair.name);
            if seen.contains(&named) {
                continue;
            }
            // Set as few other options as possible.
            let SolveResult::Sat(values) = self.solver.solve(&[*surely], &|_, _| false) else {
                continue;
            };
            seen.insert(named);
            duplicates.push(Duplicate {
                name: pair.name.clone(),
                file: pair.file.clone(),
                line: pair.line,
                condition: distinguishing_condition(&[&self.enabled(&values)], &those),
            });
        }
        duplicates
    }

    fn choose(&self, most: usize) -> (Vec<Vec<CfgSet>>, Option<PartialCoverage>) {
        if let Some(count) = self.count()
            && count <= most as u64
        {
            return (self.enumerate_assignments(), None);
        }
        if let Some(all) = self.enumerate_distinct(most) {
            return (all, None);
        }
        let (all, every_three) = match self.solver.solve(&[self.no_duplicate], &|_, _| false) {
            // A search with more constraints would not finish either.
            SolveResult::Unknown => (Vec::new(), false),
            _ => self.cover(),
        };
        let part = PartialCoverage {
            of_at_most: self.count(),
            every_three,
        };
        (all, Some(part))
    }

    /// Every configuration, with all the assignments that produce it.
    fn enumerate_assignments(&self) -> Vec<Vec<CfgSet>> {
        let target_atoms = self.target_rows.first().map_or(0, Vec::len);
        let free = self.atoms.len() - target_atoms;
        let mut all: BTreeMap<Vec<bool>, Vec<CfgSet>> = BTreeMap::new();
        let mut order = Vec::new();
        for bits in 0..1usize << free {
            for row in &self.target_rows {
                // The first assignment sets every free option.
                let values = row.iter().copied();
                let values = values.chain((0..free).map(|at| bits >> at & 1 == 0));
                let assumptions = values.enumerate().map(|(at, is)| Lit::new(at, is));
                let assumptions: Vec<Lit> = assumptions.chain([self.no_duplicate]).collect();
                let SolveResult::Sat(values) = self.solver.solve(&assumptions, &|_, _| false)
                else {
                    continue;
                };
                let truth: Vec<bool> = self.preds.iter().map(|lit| lit.holds(&values)).collect();
                let same = all.entry(truth.clone()).or_default();
                if same.is_empty() {
                    order.push(truth);
                }
                same.push(self.enabled(&values));
            }
        }
        order.iter().filter_map(|truth| all.remove(truth)).collect()
    }

    /// Every configuration, with one assignment each, if there are at most `most`. It branches on
    /// each `#[cfg(..)]` predicate in turn, given the values of the predicates before it.
    fn enumerate_distinct(&self, most: usize) -> Option<Vec<Vec<CfgSet>>> {
        let first = |assumptions: &[Lit]| self.solver.solve(assumptions, &|_, _| false);
        let start = vec![self.no_duplicate];
        let mut pending = match first(&start) {
            SolveResult::Sat(values) => vec![(0, start, values)],
            SolveResult::Unsat => return Some(Vec::new()),
            SolveResult::Unknown => return None,
        };
        let mut all = Vec::new();
        while let Some((from, mut assumptions, values)) = pending.pop() {
            for at in from..self.preds.len() {
                let truth = match self.preds[at] {
                    lit if lit.holds(&values) => lit,
                    lit => lit.not(),
                };
                let other = [assumptions.as_slice(), &[truth.not()]].concat();
                match first(&other) {
                    SolveResult::Sat(values) => pending.push((at + 1, other, values)),
                    SolveResult::Unsat => {}
                    SolveResult::Unknown => return None,
                }
                assumptions.push(truth);
                if all.len() + pending.len() >= most {
                    return None;
                }
            }
            all.push(vec![self.enabled(&values)]);
        }
        Some(all)
    }

    /// A 3-way covering set: configurations that cover every satisfiable combination of values of
    /// every three predicates, and every piece of code. Also returns whether the coverage is
    /// complete.
    ///
    /// An error that only a probably invalid configuration has is just a warning. So each
    /// combination and each piece of code is first sought among the other configurations, and only
    /// then among all.
    fn cover(&self) -> (Vec<Vec<CfgSet>>, bool) {
        let size = self.atoms.len();
        let mut uncovered = Uncovered::new(size, true);
        let mut picked: Vec<Vec<bool>> = Vec::new();
        let mut is_complete = true;
        for assumed in [
            vec![self.no_duplicate, self.no_likely_duplicate],
            vec![self.no_duplicate],
        ] {
            let mut later = Uncovered::new(size, false);
            while let Some(wanted) = uncovered.first() {
                if self.solver.is_exhausted() {
                    is_complete = false;
                    break;
                }
                let assumptions = wanted.map(|(at, is)| Lit::new(at, is));
                match self.fill(&assumptions, &assumed, &uncovered) {
                    SolveResult::Sat(values) => {
                        uncovered.mark_covered(&values[..size]);
                        picked.push(values);
                    }
                    SolveResult::Unknown => {
                        is_complete = false;
                        uncovered.set(wanted, false);
                    }
                    SolveResult::Unsat => {
                        uncovered.set(wanted, false);
                        later.set(wanted, true);
                        // Often two of the three values already contradict each other, whatever the
                        // third is.
                        for (at, other) in [(0, 1), (0, 2), (1, 2)] {
                            let two = [&[assumptions[at], assumptions[other]], assumed.as_slice()]
                                .concat();
                            if self.solver.solve(&two, &|_, _| false) == SolveResult::Unsat {
                                uncovered.move_pair(wanted[at], wanted[other], &mut later);
                            }
                        }
                    }
                }
            }
            for lit in &self.preds {
                if !picked.iter().any(|values| lit.holds(values)) {
                    match self.fill(&[*lit], &assumed, &uncovered) {
                        SolveResult::Sat(values) => picked.push(values),
                        SolveResult::Unsat => {}
                        SolveResult::Unknown => is_complete = false,
                    }
                }
            }
            uncovered = later;
        }
        let mut seen = BTreeSet::new();
        picked.retain(|values| {
            let truth: Vec<bool> = self.preds.iter().map(|lit| lit.holds(values)).collect();
            seen.insert(truth)
        });
        let picked = picked.iter().map(|values| vec![self.enabled(values)]);
        (picked.collect(), is_complete)
    }

    /// Finds a configuration with these assumptions that covers many uncovered triples.
    fn fill(&self, assumptions: &[Lit], assumed: &[Lit], uncovered: &Uncovered) -> SolveResult {
        let size = self.atoms.len();
        let prefer = |settled: &[Option<bool>], at: usize| {
            at < size && {
                let [yes, no] = [true, false].map(|is| uncovered.gain(&settled[..size], at, is));
                yes >= no
            }
        };
        self.solver.solve(&[assumptions, assumed].concat(), &prefer)
    }
}

/// The value combinations of three predicates that are not yet covered.
struct Uncovered {
    size: usize,
    all: Vec<bool>,
    /// No triple before this index is uncovered.
    next: usize,
}

type Triple = [(usize, bool); 3];

impl Uncovered {
    /// For `size` predicates, either every triple or none.
    fn new(size: usize, is_complete: bool) -> Self {
        let mut uncovered = Self {
            size,
            all: vec![false; size * size * size * 8],
            next: 0,
        };
        if !is_complete {
            return uncovered;
        }
        for a in 0..size {
            for b in a + 1..size {
                for c in b + 1..size {
                    for bits in 0..8 {
                        let is = |nth: usize| bits >> nth & 1 == 0;
                        let at = uncovered.at([(a, is(0)), (b, is(1)), (c, is(2))]);
                        uncovered.all[at] = true;
                    }
                }
            }
        }
        uncovered
    }

    fn at(&self, [a, b, c]: Triple) -> usize {
        let bits = usize::from(a.1) | usize::from(b.1) << 1 | usize::from(c.1) << 2;
        ((a.0 * self.size + b.0) * self.size + c.0) * 8 + bits
    }

    fn first(&mut self) -> Option<Triple> {
        self.next += self.all[self.next..].iter().position(|is| *is)?;
        let (triple, bits) = (self.next / 8, self.next % 8);
        let is = |nth: usize| bits >> nth & 1 == 1;
        let (a, b, c) = (
            triple / self.size / self.size,
            triple / self.size % self.size,
            triple % self.size,
        );
        Some([(a, is(0)), (b, is(1)), (c, is(2))])
    }

    fn set(&mut self, triple: Triple, is: bool) {
        let at = self.at(triple);
        self.all[at] = is;
    }

    /// The number of uncovered triples that contain `at` with this value and two other predicates:
    /// with the values that these have, or with either value if they are unassigned.
    fn gain(&self, settled: &[Option<bool>], at: usize, is: bool) -> usize {
        let others = |from: usize| (from..self.size).filter(move |other| *other != at);
        let values = |other: usize| match settled[other] {
            Some(is) => [Some(is), None],
            None => [Some(true), Some(false)],
        };
        let mut count = 0;
        for a in others(0) {
            for b in others(a + 1) {
                for one in values(a).into_iter().flatten() {
                    for other in values(b).into_iter().flatten() {
                        let mut triple = [(a, one), (b, other), (at, is)];
                        triple.sort_unstable();
                        count += usize::from(self.all[self.at(triple)]);
                    }
                }
            }
        }
        count
    }

    /// Moves the triples with these two values, and any third, to `to`.
    fn move_pair(&mut self, one: (usize, bool), other: (usize, bool), to: &mut Self) {
        for third in (0..self.size).filter(|at| ![one.0, other.0].contains(at)) {
            for is in [true, false] {
                let mut triple = [one, other, (third, is)];
                triple.sort_unstable();
                if self.all[self.at(triple)] {
                    self.set(triple, false);
                    to.set(triple, true);
                }
            }
        }
    }

    fn mark_covered(&mut self, values: &[bool]) {
        for c in 0..values.len() {
            for b in 0..c {
                for a in 0..b {
                    self.set([(a, values[a]), (b, values[b]), (c, values[c])], false);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::parser::parse_program;

    const MOST: usize = 64;

    fn of(text: &str, package: &Package, most: usize) -> Configurations {
        found(text, package, most).unwrap_or_default()
    }

    fn found(text: &str, package: &Package, most: usize) -> Option<Configurations> {
        let program = parse_program(text).unwrap();
        configurations(&Configured::of(&program, None), package, most)
    }

    /// The first set of enabled options of each configuration.
    fn first(configs: &Configurations) -> Vec<&CfgSet> {
        configs.all.iter().map(|config| &config.on[0]).collect()
    }

    /// The configurations of a program, each as its enabled options.
    fn all(text: &str) -> Vec<String> {
        formatted(&of(text, &Package::default(), MOST))
    }

    fn formatted(configs: &Configurations) -> Vec<String> {
        let all = first(configs).into_iter().map(|on| {
            let atoms: Vec<String> = on.iter().map(ToString::to_string).collect();
            atoms.join(" ")
        });
        let mut all: Vec<String> = all.collect();
        all.sort();
        all
    }

    fn preds(all: &[&str]) -> String {
        let items = all.iter().enumerate();
        items
            .map(|(nth, pred)| format!("#[cfg({pred})]\nfn f{nth}() {{}}\n"))
            .collect()
    }

    #[test]
    fn a_visibility_determines_the_module_that_sees_the_item() {
        let limited = |limit: &str| Visibility::Restricted(limit.to_string());
        for (visibility, seen_in) in [
            (Visibility::Private, "m::n"),
            (Visibility::Public, ""),
            (limited("(crate)"), ""),
            (limited("(super)"), "m"),
            (limited("(self)"), "m::n"),
            (limited("(in crate::m)"), "m"),
            // rustc rejects it, and syn cannot parse it.
            (limited("(a::b)"), ""),
        ] {
            assert_eq!(
                visibility_module(&visibility, "m::n"),
                seen_in,
                "{visibility}"
            );
        }
    }

    #[test]
    fn platform_options_follow_the_targets_of_rustc() {
        assert!(all("fn f() {}").is_empty());
        assert_eq!(all(&preds(&["unix", "windows"])), ["", "unix", "windows"]);
        assert_eq!(
            all(&preds(&["target_os = \"linux\"", "unix"])),
            ["", "target_os = \"linux\" unix", "unix"]
        );
        // Predicates that are equal on every target give one configuration.
        assert_eq!(
            all(&preds(&["unix", "target_family = \"unix\""])),
            ["", "target_family = \"unix\" unix"]
        );
        // No target has this value, so it is a free option.
        assert_eq!(
            all(&preds(&["target_os = \"mine\""])),
            ["", "target_os = \"mine\""]
        );
    }

    #[test]
    fn an_option_that_no_target_determines_is_free() {
        assert_eq!(
            all(&preds(&["unix", "feature = \"a\""])),
            ["", "feature = \"a\"", "feature = \"a\" unix", "unix"]
        );
        // Assignments that give every `#[cfg(..)]` the same value are one configuration.
        assert_eq!(
            all(&preds(&["any(test, feature = \"a\")"])).len(),
            2,
            "present or absent"
        );
        assert_eq!(
            all(&preds(&["panic = \"abort\"", "panic = \"unwind\""])),
            ["panic = \"abort\"", "panic = \"unwind\""]
        );
        assert_eq!(all(&preds(&["panic = \"abort\""])).len(), 2);
    }

    #[test]
    fn a_compile_error_excludes_a_configuration() {
        let cfgs = preds(&["unix", "windows"]);
        let only = "#[cfg(not(any(unix, windows)))]\ncompile_error!(\"unix or windows\");\n";
        assert_eq!(all(&format!("{cfgs}{only}")), ["unix", "windows"]);
        let inside = "fn g() {\n#[cfg(windows)]\ncompile_error!(\"no\");\n}\n";
        assert_eq!(all(&format!("{cfgs}{inside}")), ["", "unix"]);
        // A `compile_error!` in every configuration leaves none.
        assert!(all(&format!("{cfgs}compile_error!(\"no\");\n")).is_empty());
    }

    #[test]
    fn a_feature_enables_the_features_it_lists() {
        let set = |all: &[&str]| all.iter().map(ToString::to_string).collect();
        let package = Package {
            implies: [("a".to_string(), set(&["b", "unasked"]))].into(),
            crates: None,
        };
        let text = preds(&["feature = \"a\"", "feature = \"b\""]);
        assert_eq!(
            formatted(&of(&text, &package, MOST)),
            ["", "feature = \"a\" feature = \"b\"", "feature = \"b\""]
        );
    }

    #[derive(Debug, PartialEq)]
    enum Conflict {
        Never,
        Likely,
        Surely,
    }

    /// Two definitions of one name under `a` and `b`: whether they certainly conflict, probably
    /// conflict, or do not.
    #[track_caller]
    fn assert_conflict(one: &str, other: &str, rest: &str, conflict: Conflict) {
        for (one, other) in [(one, other), (other, one)] {
            let text = format!("#[cfg(a)]\n{one}\n#[cfg(b)]\n{other}\n{rest}\n");
            let configs = of(&text, &Package::default(), MOST);
            let both = configs
                .all
                .iter()
                .find(|config| config.on[0].iter().count() == 2);
            let found = match both.map(|config| &config.doubt) {
                None => Conflict::Surely,
                Some(Some(doubt)) => {
                    assert_eq!(doubt.why, Why::Duplicate);
                    Conflict::Likely
                }
                Some(None) => Conflict::Never,
            };
            assert_eq!(found, conflict, "{text}");
            assert_eq!(
                configs.all.len(),
                if both.is_some() { 4 } else { 3 },
                "{text}"
            );
            let conditions = configs
                .duplicates
                .iter()
                .map(|one| one.condition.as_deref().unwrap());
            let conditions: Vec<&str> = conditions.collect();
            match conflict {
                Conflict::Surely => assert_eq!(conditions, ["where `a` and `b`"], "{text}"),
                _ => assert!(conditions.is_empty(), "{text}: {conditions:?}"),
            }
        }
    }

    #[test]
    fn a_duplicate_definition_makes_a_configuration_invalid() {
        use Conflict::{Likely, Never, Surely};
        assert_conflict("fn f() {}", "fn f() {}", "", Surely);
        assert_conflict("struct T;", "enum T {}", "", Surely);
        assert_conflict("mod m {}", "struct m { n: u64 }", "", Surely);
        assert_conflict("fn f() {}", "use m::f;", "mod m { pub fn f() {} }", Surely);
        assert_conflict(
            "impl Clone for T {}",
            "impl Clone for T {}",
            "struct T;",
            Surely,
        );
        assert_conflict(
            "impl T { fn f() {} }",
            "impl T { fn f() {} }",
            "struct T;",
            Surely,
        );
        assert_conflict("use std::time::Instant;", "struct Instant;", "", Surely);
        // Each is in a different namespace.
        assert_conflict("fn f() {}", "mod f {}", "", Never);
        assert_conflict("fn T() {}", "struct T { n: u64 }", "", Never);
        assert_conflict("mod f {}", "use m::f;", "mod m { pub fn f() {} }", Never);
        assert_conflict("use m::T;", "fn T() {}", "mod m { pub enum T {} }", Never);
        // These define no name.
        assert_conflict("const _: u64 = 1;", "const _: u64 = 1;", "", Never);
        assert_conflict("use m::A as _;", "use m::B as _;", "", Never);
        assert_conflict("use m::*;", "use n::*;", "", Never);
        // `impl` blocks for two instantiations of one type.
        assert_conflict(
            "impl T<u8> { fn f() {} }",
            "impl T<u16> { fn f() {} }",
            "struct T<X>(X);",
            Never,
        );
        // A `use` imports only what is visible where it is written.
        let hidden = "mod m { pub mod run {} fn run() {} }";
        assert_conflict("use m::run;", "fn run() {}", hidden, Never);
        assert_conflict("use m::run;", "mod run {}", hidden, Surely);
        let shown = "mod m { pub mod run {} pub(crate) fn run() {} }";
        assert_conflict("use m::run;", "fn run() {}", shown, Surely);
        assert_conflict("use std::f64::consts::E;", "enum E {}", "", Never);
        // For an item of another crate, only the naming convention tells the namespace.
        assert_conflict("use log::Entry;", "struct Entry { n: u64 }", "", Likely);
        assert_conflict("use log::entry;", "fn entry() {}", "", Likely);
        assert_conflict("use log::entry;", "struct entry { n: u64 }", "", Never);
    }

    #[test]
    fn the_distinguishing_condition_is_short() {
        let on = |all: &[&str]| -> CfgSet { all.iter().map(|one| Atom::new(one, None)).collect() };
        let place = |these: &[&[&str]], those: &[&[&str]]| {
            let [these, those] = [these, those].map(|all| {
                let all = all.iter().map(|one| on(one));
                all.collect::<Vec<CfgSet>>()
            });
            distinguishing_condition(
                &these.iter().collect::<Vec<_>>(),
                &those.iter().collect::<Vec<_>>(),
            )
        };
        assert_eq!(place(&[&["a"], &[]], &[]), None);
        assert_eq!(place(&[&["a"]], &[&[]]).unwrap(), "where `a`");
        assert_eq!(place(&[&[]], &[&["a"]]).unwrap(), "where `not(a)`");
        assert_eq!(
            place(&[&["a"], &["a", "b"]], &[&["b"], &[]]).unwrap(),
            "where `a`"
        );
        assert_eq!(
            place(&[&["a"]], &[&["b"], &["a", "b"], &[]]).unwrap(),
            "where `a` and `not(b)`"
        );
        // Neither one literal nor two distinguish them.
        assert_eq!(
            place(&[&["a"], &["b"]], &[&["a", "b"], &[]]).unwrap(),
            "for example, where `a` and `not(b)`"
        );
    }

    /// The value combinations of every three of these features that occur in the configurations.
    fn triples(configs: &[&CfgSet], names: &[String]) -> BTreeSet<Vec<(usize, bool)>> {
        let mut out = BTreeSet::new();
        for on in configs {
            let has = |at: usize| (at, on.has(&Atom::new("feature", Some(&names[at]))));
            for a in 0..names.len() {
                for b in 0..a {
                    out.extend((0..b).map(|c| vec![has(c), has(b), has(a)]));
                }
            }
        }
        out
    }

    #[test]
    fn too_many_configurations_are_covered_three_way() {
        const COUNT: usize = 12;
        let names: Vec<String> = (0..COUNT).map(|nth| format!("f{nth}")).collect();
        let each: Vec<String> = names
            .iter()
            .map(|name| format!("feature = \"{name}\""))
            .collect();
        let mut text = preds(&each.iter().map(String::as_str).collect::<Vec<_>>());
        let configs = of(&text, &Package::default(), MOST);
        let part = PartialCoverage {
            of_at_most: Some(4096),
            every_three: true,
        };
        assert_eq!(configs.part, Some(part));
        assert!(configs.all.len() < 40, "{}", configs.all.len());
        let every = COUNT * (COUNT - 1) * (COUNT - 2) / 6 * 8;
        assert_eq!(triples(&first(&configs), &names).len(), every);

        // Code that requires more than three of them is covered, too.
        let expected: Vec<String> = each
            .iter()
            .enumerate()
            .map(|(nth, one)| match nth % 3 {
                0 => one.clone(),
                _ => format!("not({one})"),
            })
            .collect();
        text.push_str(&format!(
            "#[cfg(all({}))]\nfn all() {{}}\n",
            expected.join(", ")
        ));
        let configs = of(&text, &Package::default(), MOST);
        let has = |on: &CfgSet, at: usize| on.has(&Atom::new("feature", Some(&names[at])));
        let is_expected = |on: &CfgSet| (0..COUNT).all(|at| has(on, at) == (at % 3 == 0));
        assert!(first(&configs).into_iter().any(is_expected));
        // If the limit is the number of configurations, none is left out.
        let configs = of(&text, &Package::default(), 4096);
        assert_eq!((configs.part, configs.all.len()), (None, 4096));
    }

    #[test]
    fn invalid_configurations_are_not_selected() {
        // Twelve features, of which `f0` and `f1` conflict.
        let names: Vec<String> = (0..12).map(|nth| format!("feature = \"f{nth}\"")).collect();
        let mut text = preds(&names.iter().map(String::as_str).collect::<Vec<_>>());
        text.push_str("#[cfg(feature = \"f0\")]\nstruct T;\n#[cfg(feature = \"f1\")]\nstruct T;\n");
        let configs = of(&text, &Package::default(), MOST);
        let both = |on: &CfgSet| ["f0", "f1"].map(|one| on.has(&Atom::new("feature", Some(one))));
        assert!(
            first(&configs)
                .into_iter()
                .all(|on| both(on) != [true, true])
        );
        assert_eq!(configs.duplicates.len(), 1, "{:?}", configs.duplicates);
        assert_eq!(configs.duplicates[0].name, "T");
    }

    /// The `feature = "..."` predicates for `count` features.
    fn features(name: &str, count: usize) -> Vec<String> {
        let all = 0..count;
        all.map(|nth| format!("feature = \"{name}{nth}\""))
            .collect()
    }

    /// `compile_error!`s that require exactly one of these.
    fn exactly_one(all: &[String]) -> String {
        let mut text = format!(
            "#[cfg(not(any({})))]\ncompile_error!(\"one\");\n",
            all.join(", ")
        );
        for (nth, one) in all.iter().enumerate() {
            for other in &all[nth + 1..] {
                text.push_str(&format!(
                    "#[cfg(all({one}, {other}))]\ncompile_error!(\"one\");\n"
                ));
            }
        }
        text
    }

    #[test]
    fn code_for_none_or_all_of_many_features_is_covered() {
        for count in [11, 12, 13, 16, 30] {
            let all = features("f", count);
            for (expected, is_set) in [
                (format!("not(any({}))", all.join(", ")), false),
                (format!("all({})", all.join(", ")), true),
            ] {
                let each: Vec<&str> = all.iter().map(String::as_str).collect();
                let text = format!("{}#[cfg({expected})]\nfn last() {{}}\n", preds(&each));
                let configs = of(&text, &Package::default(), MOST);
                let has_all = |on: &CfgSet| on.iter().count() == if is_set { count } else { 0 };
                assert!(first(&configs).into_iter().any(has_all), "{expected}");
                assert!(configs.part.is_some_and(|part| part.every_three));
            }
        }
    }

    #[test]
    fn one_of_each_group_is_found_for_any_number_of_groups() {
        for (groups, size) in [(4, 3), (6, 2), (6, 3), (8, 2)] {
            let all = (0..groups).map(|group| features(&format!("g{group}x"), size));
            let all: Vec<Vec<String>> = all.collect();
            let mut text: String = all.iter().map(|group| exactly_one(group)).collect();
            let each: Vec<&str> = all.iter().flatten().map(String::as_str).collect();
            text.push_str(&preds(&each));
            let configs = of(&text, &Package::default(), MOST);
            let count = size.pow(groups);
            match count <= MOST {
                true => assert_eq!((configs.all.len(), &configs.part), (count, &None)),
                false => assert!(configs.part.as_ref().is_some_and(|part| part.every_three)),
            }
            // Every satisfiable triple: no two features of one group, and not all of one group
            // unset.
            let names =
                (0..groups).flat_map(|group| (0..size).map(move |nth| format!("g{group}x{nth}")));
            let names: Vec<String> = names.collect();
            let may_be = |triple: &[(usize, bool)]| {
                (0..groups as usize).all(|group| {
                    let of_group = triple.iter().copied().filter(|(at, _)| at / size == group);
                    let (yes, no): (Vec<_>, Vec<_>) = of_group.partition(|(_, is)| *is);
                    yes.len() < 2 && no.len() < size
                })
            };
            let mut every = BTreeSet::new();
            for c in 0..names.len() {
                for (b, a) in (0..c).flat_map(|b| (0..b).map(move |a| (b, a))) {
                    for bits in 0..8 {
                        let is = |nth: usize| bits >> nth & 1 == 1;
                        every.insert(vec![(a, is(0)), (b, is(1)), (c, is(2))]);
                    }
                }
            }
            every.retain(|triple| may_be(triple));
            assert_eq!(
                triples(&first(&configs), &names),
                every,
                "{groups} of {size}"
            );
            // One feature of each group is set, and each feature is set at least once.
            let on = configs.all.iter().map(|config| &config.on[0]);
            assert!(on.clone().all(|on| on.iter().count() == groups as usize));
            let seen: BTreeSet<&Atom> = on.flat_map(CfgSet::iter).collect();
            assert_eq!(seen.len(), each.len());
            // Exclusions by `compile_error!` are not reported as duplicates.
            assert!(configs.duplicates.is_empty());
        }
    }

    #[test]
    fn exactly_one_of_many_gives_few_configurations() {
        let all = features("chip", 40);
        let sizes = all
            .iter()
            .map(|one| format!("#[cfg({one})]\nconst SIZE: u64 = 1;\n"));
        let sizes: String = sizes.collect();
        let configs = of(
            &format!("{}{sizes}", exactly_one(&all)),
            &Package::default(),
            MOST,
        );
        assert_eq!((configs.all.len(), configs.part), (40, None));
        assert!(configs.duplicates.is_empty());
        // As many configurations as the limit, and one more.
        let few = format!("{}{}", exactly_one(&all[..10]), preds(&[&all[0]]));
        let few = format!(
            "{few}{}",
            preds(&all[..10].iter().map(String::as_str).collect::<Vec<_>>())
        );
        assert!(of(&few, &Package::default(), 10).part.is_none());
        assert!(of(&few, &Package::default(), 9).part.is_some());
        // Without the `compile_error!`, the duplicate is reported, once.
        let configs = of(&sizes, &Package::default(), MOST);
        assert_eq!((configs.all.len(), configs.part), (41, None));
        assert_eq!(configs.duplicates.len(), 1, "{:?}", configs.duplicates);
    }

    #[test]
    fn triples_are_covered_without_a_doubt_where_possible() {
        // Twelve features, of which `f0` and `f1` probably conflict.
        const COUNT: usize = 12;
        let names: Vec<String> = (0..COUNT).map(|nth| format!("f{nth}")).collect();
        let each = features("f", COUNT);
        let mut text = preds(&each.iter().map(String::as_str).collect::<Vec<_>>());
        text.push_str("#[cfg(feature = \"f0\")]\nuse log::Entry;\n#[cfg(feature = \"f1\")]\nstruct Entry { n: u64 }\n");
        let configs = of(&text, &Package::default(), MOST);
        let sure = configs.all.iter().filter(|config| config.doubt.is_none());
        let sure: Vec<&CfgSet> = sure.map(|config| &config.on[0]).collect();
        // All triples but those that set both, with any third.
        let every = COUNT * (COUNT - 1) * (COUNT - 2) / 6 * 8;
        assert_eq!(triples(&sure, &names).len(), every - (COUNT - 2) * 2);
        assert_eq!(triples(&first(&configs), &names).len(), every);
    }

    #[test]
    fn the_covering_set_matches_exhaustive_enumeration() {
        const COUNT: usize = 8;
        let names: Vec<String> = (0..COUNT).map(|nth| format!("f{nth}")).collect();
        let mut seed = 11u64;
        let mut next = |sides: usize| {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            (seed >> 33) as usize % sides
        };
        let (mut hidden, mut doubted) = (0, 0);
        for _ in 0..60 {
            // Random literals, each a feature and its value: `f0`, or `not(f1)`.
            let mut some = |count: usize| -> BTreeMap<usize, bool> {
                (0..count).map(|_| (next(COUNT), next(2) == 0)).collect()
            };
            let ruled_out: Vec<_> = (0..12).map(|nth| some(2 + nth % 2)).collect();
            let code: Vec<_> = (0..6).map(|_| some(6)).collect();
            let literals = |all: &BTreeMap<usize, bool>| {
                let each = all.iter().map(|(at, is)| match is {
                    true => format!("feature = \"f{at}\""),
                    false => format!("not(feature = \"f{at}\")"),
                });
                each.collect::<Vec<_>>().join(", ")
            };
            // One item for each feature, so that no two assignments are one configuration.
            let each = features("f", COUNT);
            let mut text = preds(&each.iter().map(String::as_str).collect::<Vec<_>>());
            for all in &ruled_out {
                text.push_str(&format!(
                    "#[cfg(all({}))]\ncompile_error!(\"\");\n",
                    literals(all)
                ));
            }
            for (nth, all) in code.iter().enumerate() {
                text.push_str(&format!(
                    "#[cfg(all({}))]\nfn c{nth}() {{}}\n",
                    literals(all)
                ));
            }
            text.push_str("#[cfg(feature = \"f0\")]\nuse log::Entry;\n#[cfg(feature = \"f1\")]\nstruct Entry { n: u64 }\n");

            let configs = of(&text, &Package::default(), 1);
            let on = |bits: usize| -> CfgSet {
                let there = (0..COUNT).filter(|at| bits >> at & 1 == 1);
                there
                    .map(|at| Atom::new("feature", Some(&names[at])))
                    .collect()
            };
            let has = |on: &CfgSet, at: usize| on.has(&Atom::new("feature", Some(&names[at])));
            let holds = |on: &CfgSet, all: &BTreeMap<usize, bool>| {
                all.iter().all(|(at, is)| has(on, *at) == *is)
            };
            let every = (0..1 << COUNT).map(on);
            let every: Vec<CfgSet> = every
                .filter(|on| !ruled_out.iter().any(|all| holds(on, all)))
                .collect();
            let seen: Vec<&CfgSet> = first(&configs);
            let sure = |on: &&CfgSet| !(has(on, 0) && has(on, 1));
            for (every, seen) in [
                (every.iter().collect::<Vec<_>>(), seen.clone()),
                (
                    every.iter().filter(sure).collect(),
                    seen.into_iter().filter(sure).collect(),
                ),
            ] {
                assert_eq!(triples(&seen, &names), triples(&every, &names), "{text}");
                for all in &code {
                    let is_in = |configs: &[&CfgSet]| configs.iter().any(|on| holds(on, all));
                    assert_eq!(is_in(&seen), is_in(&every), "{all:?} of\n{text}");
                    hidden += usize::from(!is_in(&every));
                }
            }
            doubted += configs
                .all
                .iter()
                .filter(|config| config.doubt.is_some())
                .count();
        }
        assert!(hidden > 50 && doubted > 50, "{hidden} {doubted}");
    }

    #[test]
    fn an_exhausted_search_is_not_reported_as_unsatisfiable() {
        // The pigeonhole problem: `things` items in `places` places, no two in one place.
        let text = |things: usize, places: usize| {
            let at = |thing: usize, place: usize| format!("feature = \"t{thing}p{place}\"");
            let mut text = String::new();
            for thing in 0..things {
                let all: Vec<String> = (0..places).map(|place| at(thing, place)).collect();
                text.push_str(&format!(
                    "#[cfg(not(any({})))]\ncompile_error!(\"\");\n",
                    all.join(", ")
                ));
                for (other, place) in
                    (0..thing).flat_map(|other| (0..places).map(move |place| (other, place)))
                {
                    let two = format!("{}, {}", at(thing, place), at(other, place));
                    text.push_str(&format!("#[cfg(all({two}))]\ncompile_error!(\"\");\n"));
                }
            }
            text
        };
        // Small enough to prove that there is no configuration.
        let few = of(&text(5, 4), &Package::default(), MOST);
        assert!(few.all.is_empty() && few.part.is_none());
        let many = of(&text(11, 10), &Package::default(), MOST);
        assert!(many.all.is_empty() && many.part.is_some_and(|part| !part.every_three));
    }

    #[test]
    fn a_program_that_rustc_always_rejects_has_no_configuration() {
        for text in [
            "#[cfg(unix)]\nfn f() {}\ncompile_error!(\"no\");\n",
            "#[cfg(unix)]\nfn f() {}\n#[cfg(not(unix))]\nfn f() {}\n#[cfg(any(unix, not(unix)))]\nfn f() {}\n",
        ] {
            let configs = found(text, &Package::default(), MOST);
            let configs = configs.expect("it has a `#[cfg(..)]`");
            assert!(configs.all.is_empty() && configs.part.is_none(), "{text}");
        }
        assert!(found("fn f() {}\n", &Package::default(), MOST).is_none());
    }

    #[test]
    fn a_cfg_in_the_arguments_of_a_macro_call_in_a_body_counts() {
        const ARG: &str = "{ #[cfg(test)] { g(); } 1 }";
        const ID: &str = "macro_rules! id { ($e:expr) => { $e }; }\n";
        for text in [
            // Whichever macro it is.
            format!("fn f() {{ vec![{ARG}]; }}"),
            format!("fn f() {{ dep::m!({ARG}); }}"),
            format!("fn f() {{ stringify!({ARG}); }}"),
            format!("{ID}fn f() {{ id!({ARG}); }}"),
            format!("fn f() {{ vec![dep::m!({ARG})]; }}"),
            // In every text that has bodies or values.
            format!("trait T {{ fn f() {{ vec![{ARG}]; }} }}"),
            format!("#[effect] trait T {{ fn f(&self) {{ vec![{ARG}]; }} }}"),
            format!("static A: bool = matches!({ARG}, 1);"),
            format!("struct S;\nimpl S {{ fn f() with {{}} {{ vec![{ARG}]; }} }}"),
            format!(
                "struct S;\nimpl S {{ fn f() with {{}} {{}} const A: bool = matches!({ARG}, 1); }}"
            ),
            format!("macro_rules! m {{ () => {{ fn f() {{ vec![{ARG}]; }} }}; }}\nm!();"),
            format!("macro_rules! m {{ () => {{ vec![{ARG}] }}; }}\nfn f() {{ m!(); }}"),
        ] {
            assert_eq!(all(&text), ["", "test"], "{text}");
        }
        // Together with the enclosing predicate.
        let nested = "fn f() { #[cfg(unix)] vec![{ #[cfg(not(unix))] { g(); } 1 }]; }";
        let program = parse_program(nested).unwrap();
        let collected = Collected::of(&Configured::of(&program, None));
        let preds: Vec<String> = collected.preds.iter().map(ToString::to_string).collect();
        let is_never = |pred: &String| pred.starts_with("all(unix, not(unix)");
        assert!(preds.iter().any(is_never), "{preds:?}");
        // The arguments in a contract are not evaluated.
        let contract = format!("fn f(n: u64) requires matches!({ARG}, 1) {{}}");
        assert!(found(&contract, &Package::default(), MOST).is_none());
    }

    #[test]
    fn a_compile_error_in_arguments_counts_only_for_a_standard_macro() {
        const ARG: &str = "{ #[cfg(not(unix))] compile_error!(\"no\"); 1 }";
        const IGNORE: &str = "macro_rules! ignore { ($($t:tt)*) => { 1 }; }\n";
        for text in [
            format!("fn f() {{ vec![{ARG}]; }}"),
            format!("fn f() {{ vec![vec![{ARG}]]; }}"),
            "fn f() { #[cfg(not(unix))] vec![compile_error!(\"no\")]; }".to_string(),
        ] {
            assert_eq!(all(&text), ["unix"], "{text}");
        }
        for text in [
            format!("{IGNORE}fn f() {{ ignore!({ARG}); }}"),
            format!("{IGNORE}fn f() {{ vec![ignore!({ARG})]; }}"),
            format!("fn f() {{ dep::m!({ARG}); }}"),
            format!("fn f() {{ macro_rules! vec {{ ($($t:tt)*) => {{ 1 }}; }} vec![{ARG}]; }}"),
            format!(
                "fn f() {{ dbg!({{ macro_rules! vec {{ ($($t:tt)*) => {{ 1 }}; }} vec![{ARG}] }}); }}"
            ),
            // Nor does a duplicate definition, whatever the macro is.
            "fn f() { vec![{ #[cfg(not(unix))] fn d() {} #[cfg(all(not(unix)))] fn d() {} 1 }]; }"
                .to_string(),
        ] {
            assert_eq!(all(&text), ["", "unix"], "{text}");
        }
    }

    #[test]
    fn a_cfg_that_a_macro_generates_counts_like_a_written_one() {
        // The predicate is assembled from the arguments of the call.
        let gated = "macro_rules! gated { ($f:literal) => { #[cfg(feature = $f)] fn f() {} }; }\n";
        assert_eq!(
            all(&format!("{gated}gated!(\"a\");\n")),
            ["", "feature = \"a\""]
        );
        let options = of(
            &format!("{gated}gated!(\"a\");\n"),
            &Package::default(),
            MOST,
        )
        .options;
        assert_eq!(options, BTreeSet::from([Atom::new("feature", Some("a"))]));
        // A macro that is not called has no code.
        assert!(all(gated).is_empty());
        for text in [
            // Among the members of a block, and in a function body.
            "macro_rules! m { () => { #[cfg(test)] fn f() {} }; }\nstruct S;\nimpl S { m!(); }\n",
            "macro_rules! m { () => { #[cfg(test)] { g(); } }; }\nfn f() { m!(); }\n",
            "fn f() { macro_rules! m { () => { #[cfg(test)] { g(); } }; } m!(); }\n",
            "macro_rules! m { () => { #[cfg(test)] { g(); } }; }\nmacro_rules! n { () => { m!() }; }\nfn f() { n!(); }\n",
            "macro_rules! m { () => { #[cfg(test)] { g(); } }; }\nmacro_rules! n { () => { fn f() { m!(); } }; }\nn!();\n",
            // Definitions of one macro.
            "#[cfg(test)] macro_rules! m { () => { fn f() {} }; }\n#[cfg(not(test))] macro_rules! m { () => {}; }\nm!();\n",
        ] {
            assert_eq!(all(text), ["", "test"], "{text}");
        }
        // A `compile_error!` and a duplicate definition in an expansion exclude a configuration.
        let error =
            "macro_rules! m { () => { #[cfg(not(unix))] compile_error!(\"no\"); }; }\nm!();\n";
        assert_eq!(all(error), ["unix"]);
        for text in [
            "macro_rules! m { ($p:meta) => { #[cfg($p)] fn f() {} }; }\nm!(unix);\nm!(test);\n",
            "macro_rules! m { ($p:meta) => { #[cfg($p)] fn f() {} }; }\nstruct S;\nimpl S { m!(unix); #[cfg(test)] fn f() with {} {} }\n",
        ] {
            assert_eq!(all(text), ["", "test", "unix"], "{text}");
        }
    }
}
