//! Conditional compilation: the program as rustc sees it in one configuration.
//!
//! Removed code is replaced by blanks, so that every byte, line, and item of the remaining code
//! keeps its position. A diagnostic of one configuration can then be compared with a diagnostic of
//! another:
//!
//! ```text
//! #[cfg(unix)]        where `unix` is unset:
//! one();
//! #[cfg(not(unix))]   #[cfg(not(unix))]
//! two();              two();
//! ```
//!
//! `#[cfg(..)]` is processed wherever rustc removes code: on an item, a statement, a member of an
//! `impl` or a trait, a field, a variant, an arm, a parameter, an element of a list, and as
//! `#![cfg(..)]` at the start of a module. `cfg_attr(..)` and `cfg!(..)` are not processed: the code
//! that depends on them is treated as present. The arguments of a macro call in a body are processed
//! as far as the macro is known to evaluate the `#[cfg(..)]`s in them
//! ([`cfg_args`]). The expansion of a macro of the program is processed when
//! it is expanded ([`macros`](crate::domain::macros)), with [`strip_tokens`] and
//! [`strip_statements`]. Its code is on the line of the call, so what is removed from it is not among
//! the [`RemovedLines`].

use std::collections::BTreeSet;
use std::ops::Range;

use proc_macro2::{Delimiter, Group, TokenStream, TokenTree, token_stream};
use quote::ToTokens;
use syn::parse::Parser;
use syn::spanned::Spanned;
use syn::visit::{self, Visit};

use crate::domain::ast::{Diagnostic, FnDecl, ImplBlock, Item, Program, Span};
use crate::domain::body::parse_body;
use crate::domain::cfg::{CfgSet, KnownCfg, Pred, attrs_of};
use crate::domain::cfg_args;
use crate::domain::macros::{Configured, Macros};
use crate::domain::symbols::{foreign_item, submodule};
use crate::domain::word::is_name;

/// The ranges of a text that have a `#[cfg(..)]`, each with its predicate.
pub type CfgRanges = Vec<(Range<usize>, Pred)>;

/// Collects the ranges of a text that have a `#[cfg(..)]`, outside of the arguments of macro calls.
pub struct CfgCollector<'a> {
    text: &'a str,
    pub cfg_ranges: CfgRanges,
}

impl<'a> CfgCollector<'a> {
    /// `text` is the text that the visited syntax was parsed from.
    pub fn new(text: &'a str) -> Self {
        Self {
            text,
            cfg_ranges: Vec::new(),
        }
    }

    /// `in_list`: the range includes the following comma.
    fn record(&mut self, node: &impl ToTokens, in_list: bool) {
        let pred = Pred::of(&attrs_of(node));
        if pred.is_none() {
            return;
        }
        let mut range = node.span().byte_range();
        let behind = &self.text[range.end..];
        let rest = behind.trim_start();
        if in_list && rest.starts_with(',') {
            range.end += behind.len() - rest.len() + 1;
        }
        self.cfg_ranges.push((range, pred));
    }
}

macro_rules! record_cfgs {
    ($($visit:ident($node:ident, $in_list:literal);)*) => {
        impl<'ast> Visit<'ast> for CfgCollector<'_> {
            fn visit_foreign_item(&mut self, node: &'ast syn::ForeignItem) {
                self.record(node, false);
                visit::visit_foreign_item(self, &foreign_item(node));
            }

            $(fn $visit(&mut self, node: &'ast syn::$node) {
                self.record(node, $in_list);
                visit::$visit(self, node);
            })*
        }
    };
}

record_cfgs! {
    visit_item(Item, false);
    visit_impl_item(ImplItem, false);
    visit_trait_item(TraitItem, false);
    visit_stmt(Stmt, false);
    visit_expr(Expr, true);
    visit_arm(Arm, true);
    visit_field(Field, true);
    visit_variant(Variant, true);
    visit_field_value(FieldValue, true);
    visit_field_pat(FieldPat, true);
    visit_pat(Pat, true);
    visit_fn_arg(FnArg, true);
    visit_generic_param(GenericParam, true);
}

/// The `#[cfg(..)]` ranges of a text that `read` visits. Parse errors are reported elsewhere.
fn cfg_ranges<'a>(text: &'a str, read: impl FnOnce(&mut CfgCollector<'a>)) -> CfgRanges {
    let mut collector = CfgCollector::new(text);
    if text.contains("cfg") {
        read(&mut collector);
    }
    collector.cfg_ranges
}

/// The ranges in some items.
pub fn in_items(text: &str) -> CfgRanges {
    cfg_ranges(text, |collector| {
        if let Ok(file) = syn::parse_file(text) {
            collector.visit_file(&file);
        }
    })
}

/// The ranges in a function body with its braces, which may use the syntax of rsfx.
pub fn in_body(text: &str) -> CfgRanges {
    cfg_ranges(text, |collector| {
        if let Ok(body) = parse_body(text, 1) {
            collector.visit_block(&body.block);
        }
    })
}

/// The ranges in a part of an item. `before` and `behind` complete the part into an item.
pub fn in_part(before: &str, text: &str, behind: &str) -> CfgRanges {
    if !text.contains("cfg") {
        return Vec::new();
    }
    // Parse errors are reported elsewhere.
    read_part(before, text, behind).unwrap_or_default()
}

/// The same as [`in_part`], with the parse error.
fn read_part(before: &str, text: &str, behind: &str) -> syn::Result<CfgRanges> {
    let (start, end) = (before.len(), before.len() + text.len());
    let whole = format!("{before}{text}{behind}");
    let file = syn::parse_file(&whole)?;
    let all = cfg_ranges(&whole, |collector| collector.visit_file(&file)).into_iter();
    let within = all.filter(|(range, _)| range.start >= start && range.end <= end);
    Ok(within
        .map(|(range, pred)| (range.start - start..range.end - start, pred))
        .collect())
}

/// Each range with its own predicate, and with that predicate combined with those of the ranges that
/// enclose it.
pub fn nested(cfg_ranges: &CfgRanges) -> impl Iterator<Item = (&Range<usize>, &Pred, Pred)> {
    cfg_ranges.iter().map(move |(range, own)| {
        let enclosing = cfg_ranges
            .iter()
            .filter(|(other, _)| other.start <= range.start && range.end <= other.end);
        let all = enclosing.fold(Pred::All(Vec::new()), |all, (_, pred)| all.and(pred));
        (range, own, all)
    })
}

fn excluded_ranges(cfg_ranges: &CfgRanges, cfg: &KnownCfg) -> Vec<Range<usize>> {
    let excluded = cfg_ranges.iter().filter(|(_, pred)| cfg.excludes(pred));
    excluded.map(|(range, _)| range.clone()).collect()
}

/// The tokens without those in the ranges `excluded` of their text. `read` are the tokens of that
/// text: the same ones, in which each has its position in the text. Those kept have the spans that
/// they had, which tell where in the program they are from.
///
/// A group without delimiters is not in the text, but its tokens are: `read` has them in its place.
/// It is removed if none of them is kept.
fn without_tokens(
    tokens: TokenStream,
    read: &mut token_stream::IntoIter,
    excluded: &[Range<usize>],
) -> TokenStream {
    let rebuilt = |group: &Group, inside: TokenStream| {
        let mut own = Group::new(group.delimiter(), inside);
        own.set_span(group.span());
        TokenTree::Group(own)
    };
    let mut kept = TokenStream::new();
    for token in tokens {
        if let TokenTree::Group(group) = &token
            && group.delimiter() == Delimiter::None
        {
            let inside = without_tokens(group.stream(), read, excluded);
            if !inside.is_empty() || group.stream().is_empty() {
                kept.extend([rebuilt(group, inside)]);
            }
            continue;
        }
        let Some(read) = read.next() else { break };
        let at = read.span().byte_range().start;
        if excluded.iter().any(|range| range.contains(&at)) {
            continue;
        }
        kept.extend([match (token, read) {
            (TokenTree::Group(group), TokenTree::Group(read)) => {
                let mut read = read.stream().into_iter();
                rebuilt(&group, without_tokens(group.stream(), &mut read, excluded))
            }
            (token, _) => token,
        }]);
    }
    kept
}

/// The tokens of a text without those in these ranges of it.
pub fn without_ranges(tokens: &TokenStream, excluded: &[Range<usize>]) -> TokenStream {
    let mut read = tokens.clone().into_iter();
    without_tokens(tokens.clone(), &mut read, excluded)
}

/// Removes from the expansion of a macro the code that `cfg` excludes. `before` and `behind`
/// complete the expansion into items. An expansion that does not parse is an error: which of its
/// code `cfg` excludes is unknown.
pub fn strip_tokens(
    tokens: TokenStream,
    (before, behind): (&str, &str),
    cfg: &KnownCfg,
) -> syn::Result<TokenStream> {
    let text = tokens.to_string();
    if !text.contains("cfg") {
        return Ok(tokens);
    }
    let cfg_ranges = read_part(before, &text, behind)?;
    let excluded = excluded_ranges(&cfg_ranges, cfg);
    if excluded.is_empty() {
        return Ok(tokens);
    }
    let mut read = text.parse::<TokenStream>()?.into_iter();
    Ok(without_tokens(tokens, &mut read, &excluded))
}

/// The expansion of a macro call in a function body.
pub struct Statements {
    /// Without the code that the configuration excludes, if one was given.
    pub code: TokenStream,
    /// The predicates of its `#[cfg(..)]`s, each combined with the enclosing ones.
    pub preds: Vec<Pred>,
}

/// Evaluates the `#[cfg(..)]`s in the expansion of a macro call in a function body, also those in the
/// arguments of the calls that `is_standard` accepts. An expansion that has a `cfg` and does not
/// parse as statements is an error: which of its code `cfg` excludes is unknown.
pub fn strip_statements(
    tokens: &TokenStream,
    cfg: Option<&KnownCfg>,
    is_standard: &dyn Fn(&syn::Macro) -> bool,
) -> anyhow::Result<Statements> {
    let text = format!("{{ {tokens} }}");
    let mut cfg_ranges = Vec::new();
    if text.contains("cfg") {
        let body = parse_body(&text, 1)?;
        cfg_ranges = self::cfg_ranges(&text, |collector| collector.visit_block(&body.block));
        cfg_ranges.extend(cfg_args::in_standard_args(&text, &body.block, is_standard));
    }
    let preds = nested(&cfg_ranges).map(|(_, _, pred)| pred).collect();
    let excluded = cfg.map_or_else(Vec::new, |cfg| excluded_ranges(&cfg_ranges, cfg));
    let code = if excluded.is_empty() {
        tokens.clone()
    } else {
        let read = text
            .parse::<TokenStream>()
            .map_err(|error| anyhow::anyhow!("{error}"))?;
        let Some(TokenTree::Group(read)) = read.into_iter().next() else {
            anyhow::bail!("the expansion has no tokens");
        };
        without_tokens(tokens.clone(), &mut read.stream().into_iter(), &excluded)
    };
    Ok(Statements { code, preds })
}

/// The ranges in a member of an `impl` that is not a method.
pub fn in_member(text: &str) -> CfgRanges {
    in_part("impl T {", text, "}")
}

/// The ranges in the signature of a function.
pub fn in_head(func: &FnDecl) -> [CfgRanges; 2] {
    [
        in_part("fn f", &func.generics, "() {}"),
        in_part("fn f", &func.params, " {}"),
    ]
}

/// The predicate of the `#![cfg(..)]`s at the start of a module.
pub fn of_module(program: &Program) -> Pred {
    let inner = program.items.iter().filter_map(|item| match item {
        Item::RawRust { text, .. } if text.trim_start().starts_with("#![") => {
            syn::Attribute::parse_inner.parse_str(text).ok()
        }
        _ => None,
    });
    Pred::of(&inner.flatten().collect::<Vec<_>>())
}

/// The predicate of the `#[cfg(..)]`s of an item. Verbatim Rust may contain more than one item:
/// each is a range of its own.
pub fn of_item(item: &Item) -> Pred {
    let of_first = |text: &str| match text.contains("cfg") {
        true => {
            let first = syn::parse_file(text).ok().and_then(|file| {
                let first = file.items.into_iter().next();
                first.map(|item| Pred::of(&attrs_of(&item)))
            });
            first.unwrap_or(Pred::All(Vec::new()))
        }
        false => Pred::All(Vec::new()),
    };
    match item {
        Item::Function(func) => Pred::of_text(&func.attr_text()),
        Item::ModInline { attrs, .. } | Item::ModDecl { attrs, .. } => Pred::of_text(attrs),
        Item::LinearStruct(decl, _) | Item::EffectStruct(decl) => of_first(&decl.raw_struct),
        Item::EffectTrait(decl) => of_first(&decl.raw_trait),
        Item::ImplBlock(block) => of_first(&format!("{} {{}}", block.header)),
        // Effect names are resolved over the whole program.
        Item::EffectAlias(_) | Item::RawRust { .. } => Pred::All(Vec::new()),
    }
}

/// The methods of a block that are present in `on`, each with its index in the block.
pub fn methods_on<'a>(
    block: &'a ImplBlock,
    on: &CfgSet,
) -> impl Iterator<Item = (usize, &'a FnDecl)> {
    let all = block.methods.iter().enumerate();
    all.filter(move |(_, method)| Pred::of_text(&method.attr_text()).holds(on))
}

/// A range of lines of a file (`None`: the file that the program was not read from).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LineRange {
    pub file: Option<String>,
    pub first: usize,
    pub last: usize,
    /// The source of the removed code, or its name, if its own `#[cfg(..)]` tests an option, not
    /// only an enclosing one.
    pub own_cfg: Option<String>,
}

/// The lines that a configuration removes.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RemovedLines(Vec<LineRange>);

impl RemovedLines {
    pub fn iter(&self) -> impl Iterator<Item = &LineRange> {
        self.0.iter()
    }

    /// Whether a diagnostic is at a removed line. A diagnostic without a file matches any file.
    pub fn contains(&self, diagnostic: &Diagnostic) -> bool {
        self.0.iter().any(|lines| {
            let is_file =
                diagnostic.file.is_none() || lines.file.is_none() || lines.file == diagnostic.file;
            is_file && (lines.first..=lines.last).contains(&diagnostic.line)
        })
    }

    fn add(&mut self, file: Option<&str>, first: usize, last: usize) {
        self.0.push(LineRange {
            file: file.map(str::to_string),
            first,
            last,
            own_cfg: None,
        });
    }

    fn add_text(&mut self, file: Option<&str>, first: usize, text: &str) {
        self.add(file, first, first + text.matches('\n').count());
    }

    fn add_function(&mut self, file: Option<&str>, func: &FnDecl) {
        let last = func.body_span.line + func.body.matches('\n').count();
        self.add(file, func.span.line, last);
    }

    fn add_item(&mut self, file: Option<&str>, item: &Item) {
        match item {
            Item::Function(func) => self.add_function(file, func),
            Item::ModInline { program, span, .. } => {
                self.add(file, span.line, span.line);
                let file = program.file.as_deref().or(file);
                program
                    .items
                    .iter()
                    .for_each(|item| self.add_item(file, item));
            }
            Item::ImplBlock(block) => {
                // Attributes are stored on their own lines, wherever they were written.
                let last = block.span.line + block.header.matches('\n').count();
                let methods = block.methods.iter().map(|method| method.span.line);
                let members = block.raw_items.iter().map(|member| member.span.line);
                let last = methods.chain(members).fold(last, usize::min);
                self.add(file, block.span.line, last);
                for method in &block.methods {
                    self.add_function(file, method);
                }
                for member in &block.raw_items {
                    self.add_text(file, member.span.line, &member.text);
                }
            }
            Item::RawRust { text, span, .. } => self.add_text(file, span.line, text),
            Item::LinearStruct(decl, _) | Item::EffectStruct(decl) => {
                self.add_text(file, decl.span.line, &decl.raw_struct);
            }
            Item::EffectTrait(decl) => self.add_text(file, decl.span.line, &decl.raw_trait),
            Item::ModDecl { span, .. } => self.add(file, span.line, span.line),
            Item::EffectAlias(_) => {}
        }
    }

    /// Marks the range at index `from` as one removed piece of code, whose own predicate is `pred`.
    fn set_own_cfg(&mut self, from: usize, pred: &Pred, code: String) {
        if let Some(first) = self.0.get_mut(from) {
            first.own_cfg = pred.has_atoms().then_some(code);
        }
    }

    /// Whether the range is removed, by itself or with enclosing code.
    pub fn contains_range(&self, lines: &LineRange) -> bool {
        self.0.iter().any(|one| {
            let encloses = one.first <= lines.first && lines.last <= one.last;
            let is_same = one.own_cfg.is_none() || one.own_cfg == lines.own_cfg;
            one.file == lines.file && encloses && is_same
        })
    }
}

/// The program as configured by `cfg`, and the removed lines. An option that `cfg` does not know is
/// unset, except in the arguments of macro calls, where the code that depends on it is kept.
pub fn strip(program: &Program, cfg: &KnownCfg) -> (Program, RemovedLines) {
    let mut stripper = Stripper {
        on: cfg.on(),
        removed: RemovedLines::default(),
    };
    let mut stripped = stripper.program(program, None);
    // The macros in scope are those of this configuration.
    if let Some(macros) = macros_for_args(&mut stripped, cfg) {
        cfg_args::strip_args(
            &mut stripped,
            &macros,
            cfg,
            &mut |text, excluded, file, first| stripper.remove(text, excluded.iter(), file, first),
        );
    }
    (stripped, stripper.removed)
}

/// The macros of a stripped program, if there is a `cfg` in the arguments of a macro call.
fn macros_for_args(stripped: &mut Program, cfg: &KnownCfg) -> Option<Macros> {
    cfg_args::is_in_program(stripped).then(|| Configured::of(stripped, Some(cfg)).macros)
}

/// Removes from a program that is stripped for `cfg` the `#[cfg(..)]`s that remain in its functions,
/// also those in the arguments of the macros of the standard library: they are true in this
/// configuration, and may be false where the text is compiled.
pub fn without_cfgs(mut stripped: Program, cfg: &KnownCfg) -> Program {
    /// The macros for the `#[cfg(..)]`s in arguments (`None`: there are none).
    type InArgs<'a> = Option<(&'a Macros, &'a KnownCfg)>;

    fn program(stripped: &mut Program, module: &str, in_args: InArgs<'_>) {
        for item in &mut stripped.items {
            match item {
                Item::ModInline {
                    name,
                    program: inner,
                    ..
                } => program(inner, &submodule(module, name.key()), in_args),
                Item::Function(func) => function(func, module, in_args),
                Item::ImplBlock(block) => {
                    let methods = block.methods.iter_mut();
                    methods.for_each(|method| function(method, module, in_args));
                }
                _ => {}
            }
        }
    }
    fn function(func: &mut FnDecl, module: &str, in_args: InArgs<'_>) {
        blank_cfgs(&mut func.body, "", |text, found| {
            if let Ok(body) = parse_body(text, 1) {
                found.visit_block(&body.block);
            }
            if let Some((macros, cfg)) = in_args {
                let mut in_args = cfg_args::cfgs_in_standard_args(text, macros, module, cfg);
                found.0.append(&mut in_args.0);
            }
        });
        let head = |text: &str, found: &mut CfgSpans| {
            if let Ok(head) = syn::parse_str::<syn::ItemFn>(&format!("fn f{text}")) {
                found.visit_item_fn(&head);
            }
        };
        blank_cfgs(&mut func.generics, "fn f", |text, found| {
            head(&format!("{text}() {{}}"), found);
        });
        blank_cfgs(&mut func.params, "fn f", |text, found| {
            head(&format!("{text} {{}}"), found);
        });
    }
    let macros = macros_for_args(&mut stripped, cfg);
    let in_args = macros.as_ref().map(|macros| (macros, cfg));
    program(&mut stripped, "", in_args);
    stripped
}

/// Blanks the `#[cfg(..)]`s that `read` finds in a text. `read` parses it with `before` before it.
fn blank_cfgs(text: &mut String, before: &str, read: impl FnOnce(&str, &mut CfgSpans)) {
    if !text.contains("cfg") {
        return;
    }
    let mut found = CfgSpans::default();
    read(text, &mut found);
    let before = before.len();
    let ranges = found.0.into_iter();
    blank_ranges(
        text,
        ranges.map(|range| range.start - before..range.end - before),
    );
}

/// Blanks these ranges of a text, except for the line breaks. A range starts and ends on a character
/// boundary.
pub fn blank_ranges(text: &mut String, ranges: impl Iterator<Item = Range<usize>>) {
    let mut out = std::mem::take(text).into_bytes();
    ranges.for_each(|range| blank(&mut out, range));
    *text = String::from_utf8_lossy(&out).into_owned();
}

fn blank(text: &mut [u8], range: Range<usize>) {
    let bytes = text.get_mut(range).into_iter().flatten();
    bytes
        .filter(|byte| **byte != b'\n')
        .for_each(|byte| *byte = b' ');
}

/// The spans of the `#[cfg(..)]`s in some Rust.
#[derive(Default)]
pub struct CfgSpans(Vec<Range<usize>>);

impl<'ast> Visit<'ast> for CfgSpans {
    fn visit_attribute(&mut self, attr: &'ast syn::Attribute) {
        if is_name(attr.path(), "cfg") {
            self.0.push(attr.span().byte_range());
        }
    }
}

/// The name of an item, or its header or text if it has no name.
fn name_of(item: &Item) -> &str {
    match item {
        Item::Function(func) => func.name.written(),
        Item::ModInline { name, .. } | Item::ModDecl { name, .. } => name.written(),
        Item::LinearStruct(decl, _) | Item::EffectStruct(decl) => decl.name.written(),
        Item::EffectTrait(decl) => decl.name.written(),
        Item::ImplBlock(block) => &block.header,
        Item::EffectAlias(decl) => decl.name.written(),
        Item::RawRust { text, .. } => text,
    }
}

struct Stripper<'a> {
    on: &'a CfgSet,
    removed: RemovedLines,
}

impl Stripper<'_> {
    /// Blanks the ranges whose predicate is false from a text that starts on line `first`.
    fn blank(
        &mut self,
        text: &mut String,
        cfg_ranges: &CfgRanges,
        file: Option<&str>,
        first: usize,
    ) {
        let on = self.on;
        let disabled = cfg_ranges.iter().filter(|(_, pred)| !pred.holds(on));
        self.remove(text, disabled, file, first);
    }

    /// Blanks these ranges of a text that starts on line `first`, and records their lines.
    fn remove<'r>(
        &mut self,
        text: &mut String,
        disabled: impl Iterator<Item = &'r (Range<usize>, Pred)>,
        file: Option<&str>,
        first: usize,
    ) {
        let mut out = std::mem::take(text).into_bytes();
        for (range, pred) in disabled {
            let line = |at: usize| first + out[..at].iter().filter(|byte| **byte == b'\n').count();
            let from = self.removed.0.len();
            self.removed.add(file, line(range.start), line(range.end));
            let code = String::from_utf8_lossy(&out[range.clone()]).into_owned();
            // A removed `compile_error!` is intended, so it is not reported as unreachable code.
            if !code.contains("compile_error") {
                self.removed.set_own_cfg(from, pred, code);
            }
            blank(&mut out, range.clone());
        }
        // A range starts and ends on a character boundary.
        *text = String::from_utf8_lossy(&out).into_owned();
    }

    fn function(&mut self, func: &mut FnDecl, file: Option<&str>) {
        let [generics, params] = in_head(func);
        let line = func.head_span.line;
        self.blank(&mut func.generics, &generics, file, line);
        self.blank(&mut func.params, &params, file, line);
        let body = in_body(&func.body);
        self.blank(&mut func.body, &body, file, func.body_span.line);
    }

    fn program(&mut self, program: &Program, file: Option<&str>) -> Program {
        let mut out = program.clone();
        let file = program.file.as_deref().or(file);
        let is_present = of_module(program).holds(self.on);
        out.mocks
            .retain(|mock| Pred::of_text(&mock.cfg).holds(self.on));
        for item in &mut out.items {
            let pred = of_item(item);
            if is_present && pred.holds(self.on) {
                self.item(item, file);
            } else {
                let from = self.removed.0.len();
                self.removed.add_item(file, item);
                self.removed
                    .set_own_cfg(from, &pred, name_of(item).to_string());
                *item = Item::RawRust {
                    docs: Vec::new(),
                    text: String::new(),
                    text_at: 0,
                    blanked: BTreeSet::new(),
                    expanded_from: None,
                    members_from: Vec::new(),
                    span: Span::new(1),
                };
            }
        }
        out
    }

    fn item(&mut self, item: &mut Item, file: Option<&str>) {
        match item {
            Item::Function(func) => self.function(func, file),
            Item::ModInline { program, .. } => *program = self.program(program, file),
            Item::LinearStruct(decl, _) | Item::EffectStruct(decl) => {
                let cfg_ranges = in_items(&decl.raw_struct);
                self.blank(&mut decl.raw_struct, &cfg_ranges, file, decl.span.line);
            }
            Item::EffectTrait(decl) => {
                let cfg_ranges = in_items(&decl.raw_trait);
                let is_removed = |at: usize| {
                    let mut enclosing = cfg_ranges.iter().filter(|(range, _)| range.contains(&at));
                    enclosing.any(|(_, pred)| !pred.holds(self.on))
                };
                decl.methods.retain(|method| !is_removed(method.params_end));
                self.blank(&mut decl.raw_trait, &cfg_ranges, file, decl.span.line);
            }
            Item::ImplBlock(block) => {
                let cfg_ranges = in_part("", &block.header, " {}");
                self.blank(&mut block.header, &cfg_ranges, file, block.span.line);
                let present: BTreeSet<usize> =
                    methods_on(block, self.on).map(|(at, _)| at).collect();
                let mut at = 0..;
                block.methods.retain_mut(|method| {
                    let is_present = at.next().is_some_and(|at| present.contains(&at));
                    match is_present {
                        true => self.function(method, file),
                        false => {
                            let from = self.removed.0.len();
                            self.removed.add_function(file, method);
                            let pred = Pred::of_text(&method.attr_text());
                            self.removed.set_own_cfg(
                                from,
                                &pred,
                                method.name.written().to_string(),
                            );
                        }
                    }
                    is_present
                });
                for member in &mut block.raw_items {
                    let cfg_ranges = in_member(&member.text);
                    self.blank(&mut member.text, &cfg_ranges, file, member.span.line);
                }
            }
            Item::RawRust { text, span, .. } => {
                let cfg_ranges = in_items(text);
                self.blank(text, &cfg_ranges, file, span.line);
            }
            Item::EffectAlias(_) | Item::ModDecl { .. } => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::cfg::Atom;
    use crate::domain::code::RsfxCode;
    use crate::domain::parser::parse_program;

    fn on(all: &[&str]) -> CfgSet {
        let atom = |one: &&str| match one.split_once('=') {
            Some((key, value)) => Atom::new(key, Some(value)),
            None => Atom::new(one, None),
        };
        all.iter().map(atom).collect()
    }

    /// The configuration with these options set, and every other one unset.
    fn known(all: &[&str]) -> KnownCfg {
        KnownCfg::complete(on(all))
    }

    /// The items of the stripped program, without the blanks.
    fn remaining(source: &str, all: &[&str]) -> String {
        let (stripped, _) = strip(&parse_program(source).unwrap(), &known(all));
        let mut out = String::new();
        fn write(program: &Program, out: &mut String) {
            for item in &program.items {
                match item {
                    Item::Function(func) => {
                        out.push_str(&format!(
                            "fn {}{}{}",
                            func.name.written(),
                            func.params,
                            func.body
                        ));
                    }
                    Item::ModInline { name, program, .. } => {
                        out.push_str(&format!("mod {} {{", name.written()));
                        write(program, out);
                        out.push('}');
                    }
                    Item::ImplBlock(block) => {
                        out.push_str(&format!("{} {{", block.header));
                        for method in &block.methods {
                            out.push_str(&format!("fn {}{}", method.name.written(), method.body));
                        }
                        block
                            .raw_items
                            .iter()
                            .for_each(|one| out.push_str(&one.text));
                        out.push('}');
                    }
                    Item::RawRust { text, .. } => out.push_str(text),
                    Item::LinearStruct(decl, _) => out.push_str(&decl.raw_struct),
                    Item::EffectTrait(decl) => {
                        out.push_str(&decl.raw_trait);
                        out.push_str(&format!("[{}]", decl.methods.len()));
                    }
                    _ => {}
                }
            }
        }
        write(&stripped, &mut out);
        out.split_whitespace().collect::<Vec<_>>().join(" ")
    }

    #[test]
    fn disabled_code_is_removed_at_every_depth() {
        for (source, unix, other) in [
            (
                "#[cfg(unix)] fn a() {} #[cfg(not(unix))] fn b() {}",
                "fn a(){}",
                "fn b(){}",
            ),
            (
                "fn f(#[cfg(unix)] a: u64, b: u64) { g(#[cfg(unix)] a, b); }",
                "fn f(#[cfg(unix)] a: u64, b: u64){ g(#[cfg(unix)] a, b); }",
                "fn f( b: u64){ g( b); }",
            ),
            (
                "fn f() { #[cfg(unix)] let n = 1; #[cfg(not(unix))] use m::g; n }",
                "fn f(){ #[cfg(unix)] let n = 1; n }",
                "fn f(){ #[cfg(not(unix))] use m::g; n }",
            ),
            (
                "fn f() { match n { #[cfg(unix)] 1 => 2, _ => T { #[cfg(unix)] a, b }, } }",
                "fn f(){ match n { #[cfg(unix)] 1 => 2, _ => T { #[cfg(unix)] a, b }, } }",
                "fn f(){ match n { _ => T { b }, } }",
            ),
            (
                "#[linear] struct T { #[cfg(unix)] a: u64, b: u64 }",
                "struct T { #[cfg(unix)] a: u64, b: u64 }",
                "struct T { b: u64 }",
            ),
            (
                "enum E { #[cfg(unix)] A, B }",
                "enum E { #[cfg(unix)] A, B }",
                "enum E { B }",
            ),
            (
                "#[effect] trait L { #[cfg(unix)] fn a(&self); fn b(&self); }",
                "trait L { #[cfg(unix)] fn a(&self); fn b(&self); }[2]",
                "trait L { fn b(&self); }[1]",
            ),
            (
                "impl S { #[cfg(unix)] fn a() with {} {} fn b() with {} {} #[cfg(unix)] const N: u8 = 1; }",
                "impl S {fn a{}fn b{}#[cfg(unix)] const N: u8 = 1;}",
                "impl S {fn b{} }",
            ),
            (
                "mod m { #![cfg(unix)] fn a() {} } mod n { fn b() {} }",
                "mod m {#![cfg(unix)]fn a(){}}mod n {fn b(){}}",
                "mod m {}mod n {fn b(){}}",
            ),
        ] {
            assert_eq!(remaining(source, &["unix"]), unix, "{source}");
            assert_eq!(remaining(source, &[]), other, "{source}");
        }
    }

    #[test]
    fn remaining_code_keeps_its_position() {
        let source = "fn f() {\n    #[cfg(unix)]\n    let s = \"枝 🌳\";\n    g()\n}\n";
        let program = parse_program(source).unwrap();
        let (stripped, removed) = strip(&program, &known(&[]));
        let body = |program: &Program| match &program.items[0] {
            Item::Function(func) => func.body.clone(),
            _ => String::new(),
        };
        let (before, after) = (body(&program), body(&stripped));
        assert_eq!(before.len(), after.len());
        assert_eq!(before.find("g()"), after.find("g()"));
        assert!(!after.contains('枝'), "{after}");
        let lines: Vec<(usize, usize)> = removed.iter().map(|one| (one.first, one.last)).collect();
        assert_eq!(lines, [(2, 3)]);
        // If nothing is removed, the program is unchanged.
        assert_eq!(
            strip(&program, &known(&["unix"])),
            (program, RemovedLines::default())
        );
    }

    /// Every position that accepts a `#[cfg(..)]`, one line each: the code that `yes` enables is
    /// named `yes`.
    const POSITIONS: &[&str] = &[
        "#[cfg(yes)] pub fn yes() {}",
        "#[cfg(yes)] use a::yes;",
        "#[cfg(yes)] pub mod yes { pub fn yes() {} }",
        "pub mod m { #[cfg(yes)] pub fn yes() {} }",
        "pub mod m { #![cfg(yes)] pub fn yes() {} }",
        "#[linear] #[cfg(yes)] pub struct T { pub yes: u64 }",
        "#[cfg(yes)] #[linear] pub struct T { pub yes: u64 }",
        "pub struct T { #[cfg(yes)] pub yes: u64, pub no: u64 }",
        "pub struct T(#[cfg(yes)] yes, u64);",
        "pub struct T<#[cfg(yes)] yes, U>(U);",
        "pub enum E { #[cfg(yes)] yes, No }",
        "pub enum E { No { #[cfg(yes)] yes: u64 } }",
        "#[effect] pub trait P { #[cfg(yes)] fn yes(&self) -> u64; }",
        "#[cfg(yes)] #[effect] pub trait P { fn yes(&self) -> u64; }",
        "#[cfg(yes)] impl T { pub fn yes(&self) {} }",
        "impl T { #[cfg(yes)] pub fn yes(&self) {} }",
        "impl T { #[cfg(yes)] pub const yes: u64 = 1; }",
        "pub fn f(#[cfg(yes)] yes: u64, n: u64) {}",
        "pub fn f<#[cfg(yes)] yes, U>(n: U) {}",
        "pub fn f() { #[cfg(yes)] yes(); }",
        "pub fn f() { #[cfg(yes)] let yes = 1; }",
        "pub fn f() { #[cfg(yes)] use a::yes; }",
        "pub fn f() { #[cfg(yes)] { yes(); } }",
        "pub fn f() { #[cfg(yes)] println!(\"yes\"); }",
        "pub fn f() -> u64 { no(); #[cfg(yes)] yes }",
        "pub fn f() { match n { #[cfg(yes)] yes => 1, _ => 2 } }",
        "pub fn f() { match n { T { #[cfg(yes)] yes, .. } => 1 } }",
        "pub fn f() { T { #[cfg(yes)] yes: 1, no: 2 } }",
        "pub fn f() { [#[cfg(yes)] yes, 2] }",
        "pub fn f() { no(#[cfg(yes)] yes, 2) }",
        "pub fn f() { if n { #[cfg(yes)] yes(); } }",
        "#[cfg(all(yes, not(other)))] pub fn yes() {}",
        "#[cfg(not(other))] #[cfg(yes)] pub fn yes() {}",
    ];

    /// The generated Rust of a program, without the rsfx constructs.
    fn lowered(program: &Program) -> String {
        use crate::domain::lower::lower_to_rust;
        use crate::domain::{changes::Changes, macros::Configured, symbols::Symbols};
        let changes = Changes::of(program, &Symbols::of(&Configured::of(program, None)));
        lower_to_rust(program, &changes).code
    }

    #[test]
    fn disabled_code_is_removed_from_every_position() {
        for position in POSITIONS {
            // The name is capitalized, but not the option in the `#[cfg(..)]`.
            let text = position.replace("yes", "Yes").replace("cfg(Yes", "cfg(yes");
            let text = text.replace("all(Yes", "all(yes");
            let program = parse_program(&format!("{text}\nfn last() {{}}\n")).unwrap();
            let (stripped, removed) = strip(&program, &known(&["yes"]));
            assert_eq!(lowered(&stripped), lowered(&program), "{text}");
            assert_eq!(removed, RemovedLines::default(), "{text}");

            let (disabled, removed) = strip(&program, &known(&[]));
            assert!(!lowered(&disabled).contains("Yes"), "{text}: {disabled:?}");
            assert!(lowered(&disabled).contains("fn last"), "{text}");
            assert_eq!(disabled.items.len(), program.items.len(), "{text}");
            assert!(
                removed.iter().all(|lines| lines.last == 1),
                "{text}: {removed:?}"
            );
            assert!(removed.iter().count() > 0, "{text}");
        }
    }

    #[test]
    fn the_removed_lines_are_recorded() {
        let text =
            "fn a() {}\n#[cfg(unix)]\nfn b() {\n}\nfn c() {\n    #[cfg(unix)]\n    d();\n}\n";
        let program = parse_program(text).unwrap();
        let (_, removed) = strip(&program, &known(&[]));
        let is_removed = |line| removed.contains(&Diagnostic::new(RsfxCode::E0101, "", line));
        let lines: Vec<usize> = (1..=8).filter(|line| is_removed(*line)).collect();
        assert_eq!(lines, [2, 3, 4, 6, 7]);
        // A diagnostic of another file.
        let other = Diagnostic::new(RsfxCode::E0101, "", 3).in_file(Some("other.rsfx"));
        assert!(removed.contains(&other) || removed.iter().all(|lines| lines.file.is_some()));
    }

    #[test]
    fn disabled_code_in_the_arguments_of_a_macro_is_removed_and_its_lines_are_recorded() {
        let text =
            "fn f() {\n    vec![\n        #[cfg(a)]\n        off(),\n        on(),\n    ];\n}\n";
        let program = parse_program(text).unwrap();
        let (stripped, removed) = strip(&program, &known(&[]));
        let body = |program: &Program| match &program.items[0] {
            Item::Function(func) => func.body.clone(),
            _ => String::new(),
        };
        let (before, after) = (body(&program), body(&stripped));
        assert!(!after.contains("off"), "{after}");
        assert_eq!(before.len(), after.len());
        assert_eq!(before.find("on()"), after.find("on()"));
        let lines: Vec<(usize, usize)> = removed.iter().map(|one| (one.first, one.last)).collect();
        assert_eq!(lines, [(3, 4)]);
        assert_eq!(
            strip(&program, &known(&["a"])),
            (program.clone(), RemovedLines::default())
        );
        // The value of `a` is unknown.
        let unknown = KnownCfg::among(CfgSet::default(), BTreeSet::new());
        assert_eq!(
            strip(&program, &unknown),
            (program, RemovedLines::default())
        );
    }

    #[test]
    fn a_true_cfg_in_the_arguments_of_a_standard_macro_can_be_removed_alone() {
        let text = "macro_rules! id { ($e:expr) => { $e }; }\n\
            fn f() { vec![#[cfg(a)] on(), vec![#[cfg(a)] deep()]]; }\n\
            fn g() { id!({ #[cfg(a)] own(); 1 }); dep::m!({ #[cfg(a)] other(); 1 }); }\n";
        let program = parse_program(text).unwrap();
        let cfg = known(&["a"]);
        let bare = without_cfgs(strip(&program, &cfg).0, &cfg);
        let rust = lowered(&bare);
        for kept in [
            "[          on(), vec![          deep()]]",
            "#[cfg(a)] own()",
            "#[cfg(a)] other()",
        ] {
            assert!(rust.contains(kept), "{kept}: {rust}");
        }
    }

    #[test]
    fn a_true_cfg_can_be_removed_alone() {
        let text = "pub fn f<#[cfg(a)] T>(#[cfg(a)] n: T) {\n    #[cfg(a)]\n    #[allow(unused)]\n    let cfg = cfg!(a);\n}\nimpl S { pub fn g(&self) { #[cfg(a)] h(); } }\n";
        let program = parse_program(text).unwrap();
        let cfg = known(&["a"]);
        let bare = without_cfgs(strip(&program, &cfg).0, &cfg);
        let rust = lowered(&bare);
        assert!(!rust.contains("#[cfg"), "{rust}");
        for kept in [
            "T>(",
            "n: T)",
            "#[allow(unused)]\n    let cfg = cfg!(a);",
            "h();",
        ] {
            assert!(rust.contains(kept), "{kept}: {rust}");
        }
    }
}
