//! Lays out the syntax of rsfx in a source whose Rust another formatter (`rustfmt`) lays out.
//!
//! ```text
//! .rsfx --> hide --> Rust with stand-ins --> rustfmt --+
//!            |                                         v
//!            +--> Hidden: what was replaced -------> restore --> .rsfx
//! ```
//!
//! [`hide`] replaces the syntax of rsfx with Rust, the stand-ins. A numbered name (`zz0`), whose
//! prefix no word of the source starts with, identifies each one:
//!
//! | rsfx | Rust |
//! |---|---|
//! | the clauses of a function | a function after it, whose statements are the clauses |
//! | `with { .. }`, `with Alias` | `zz1;` |
//! | `requires e` / `ensures e` / `covers e` | `break 'r e;` / `break 'e e;` / `break 'c e;` |
//! | `requires a, b` | `break 'r { a; b; };` |
//! | the `{ .. }` of `type A = { .. };` | `zz2< >` |
//! | `#[allow_effects(..)]`, `#[seal_fields(..)]`, `#[transition(..)]` | `#[ zz3 ]` |
//! | `using X =` | `let zzX =` |
//! | `with \|..\|` | `move \|..\|` |
//!
//! `break 'r ` has the width of `requires `, and the statements of a function have the indentation of
//! its clauses, so the lines of a contract are broken where they have to be.
//!
//! The stand-ins with a space inside brackets are written as `rustfmt` never writes them. One that
//! comes back unchanged is in code that is not to be formatted (`#[rustfmt::skip]`), and its source
//! text replaces it.
//!
//! [`Hidden::restore`] returns an error, with a line of the source, unless every stand-in came back
//! once and at its place, no comment is lost, and hiding the result gives the formatted Rust again.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use anyhow::{Error, Result, anyhow, bail};
use proc_macro2::{TokenStream, TokenTree};

use crate::domain::ast::ContractKind;
use crate::domain::parser::{
    Clause, Clauses, Row, RowAttr, RowAttrKind, Syntax, comments, is_ident_continue, read_syntax,
};
use crate::domain::word::KEYWORDS;

/// The options of the formatter of the Rust that also apply to the syntax of rsfx.
#[derive(Debug, Clone)]
pub struct LineStyle {
    pub max_width: usize,
    /// The width of a tab.
    pub tab_spaces: usize,
    /// One level of indentation.
    pub indent: String,
    pub newline: Newline,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Newline {
    /// As the first one of the source.
    Auto,
    Unix,
    Windows,
}

/// A source whose syntax of rsfx is replaced with stand-ins.
#[derive(Debug)]
pub struct Hidden {
    /// With `\n` as the newline.
    source: String,
    /// Whether the first newline of the source is `\r\n`.
    has_crlf: bool,
    rust: String,
    /// The line of the source that each line of `rust` comes from.
    lines: Vec<usize>,
    /// What each name of a stand-in starts with.
    prefix: String,
    /// By their numbers.
    stand_ins: Vec<StandIn>,
    usings: Vec<HiddenUsing>,
    with_closures: Vec<HiddenWith>,
    /// Each piece of the syntax of rsfx as a text without its layout, with its line.
    summaries: Vec<(usize, String)>,
}

#[derive(Debug)]
struct StandIn {
    /// The line of the source.
    line: usize,
    replaces: Replaced,
}

#[derive(Debug)]
enum Replaced {
    Clauses(HiddenClauses),
    /// The `with` of a [`Replaced::Clauses`], which restores it.
    With,
    EffectAlias {
        /// In the source.
        at: Range<usize>,
        row: Row,
        has_semicolon: bool,
    },
    Attr(RowAttr),
}

impl StandIn {
    /// The error if the stand-in is not once at its place in the formatted Rust.
    fn misplaced(&self) -> Error {
        let what = match &self.replaces {
            Replaced::Clauses(_) => "the clauses of this function".to_string(),
            Replaced::With => "this `with`".to_string(),
            Replaced::EffectAlias { .. } => "this effect alias".to_string(),
            Replaced::Attr(attr) => format!("this `#[{}(..)]`", attr.kind.name()),
        };
        misplaced(self.line, &what)
    }
}

fn misplaced(line: usize, what: &str) -> Error {
    anyhow!("line {line}: cannot format {what}: `rustfmt` moved or changed it")
}

#[derive(Debug)]
struct HiddenClauses {
    clauses: Clauses,
    /// What the signature has in the place of the clauses, in `Hidden::rust`.
    gap: Range<usize>,
    /// The end of the function that has the clauses, in `Hidden::rust`.
    end: usize,
}

#[derive(Debug)]
struct HiddenUsing {
    line: usize,
    /// The name in the Rust.
    stand_in: String,
    name: String,
}

#[derive(Debug)]
struct HiddenWith {
    line: usize,
    /// The position of the `move` in `Hidden::rust`.
    move_at: usize,
}

/// Replaces the syntax of rsfx in a source with Rust.
pub fn hide(source: &str) -> Result<Hidden> {
    let has_crlf = source
        .split_once('\n')
        .is_some_and(|(line, _)| line.ends_with('\r'));
    let source = source.replace("\r\n", "\n");
    let prefix = free_prefix(&source);
    Ok(Hidden {
        has_crlf,
        ..hide_with(source, prefix)?
    })
}

fn hide_with(source: String, prefix: String) -> Result<Hidden> {
    let syntax = read_syntax(&source)?;
    let mut writer = Writer::new(&source, &prefix);
    let summaries = syntax
        .iter()
        .map(|one| (writer.line_at(one.starts_at()), summary(one)))
        .collect();
    // The function whose clauses are written after it.
    let mut open: Option<(&Clauses, Range<usize>)> = None;
    for one in &syntax {
        let start = one.starts_at();
        if let Some((clauses, gap)) = open.take_if(|(clauses, _)| clauses.end <= start) {
            writer.write_clauses(clauses, gap);
        }
        match one {
            Syntax::Clauses(clauses) => open = Some((clauses, writer.write_gap(clauses))),
            Syntax::EffectAlias {
                at,
                row,
                has_semicolon,
            } => {
                let name = writer.stand_in(
                    at.start,
                    Replaced::EffectAlias {
                        at: at.clone(),
                        row: row.clone(),
                        has_semicolon: *has_semicolon,
                    },
                );
                let semicolon = if *has_semicolon { "" } else { ";" };
                writer.replace(at, &format!("{name}< >{semicolon}"));
            }
            Syntax::Attr(attr) => {
                let name = writer.stand_in(attr.at.start, Replaced::Attr(attr.clone()));
                writer.replace(&attr.at, &format!("#[ {name} ]"));
            }
            Syntax::Using {
                word,
                name,
                name_at,
            } => {
                // `r#` cannot follow the prefix; `__` has its width.
                let stand_in = format!("{prefix}{}", name.replace("r#", "__"));
                writer.replace(word, "let");
                writer.replace(&(*name_at..name_at + name.len()), &stand_in);
                writer.usings.push(HiddenUsing {
                    line: writer.line_at(word.start),
                    stand_in,
                    name: name.clone(),
                });
            }
            Syntax::WithClosure { word } => {
                writer.copy_to(word.start);
                writer.with_closures.push(HiddenWith {
                    line: writer.line_at(word.start),
                    move_at: writer.rust.len(),
                });
                writer.replace(word, "move");
            }
        }
    }
    if let Some((clauses, gap)) = open {
        writer.write_clauses(clauses, gap);
    }
    writer.copy_to(source.len());
    let Writer {
        rust,
        lines,
        stand_ins,
        usings,
        with_closures,
        ..
    } = writer;
    Ok(Hidden {
        source,
        has_crlf: false,
        rust,
        lines,
        prefix,
        stand_ins,
        usings,
        with_closures,
        summaries,
    })
}

/// Returns letters that no word of the source and no keyword starts with, as few as possible but at
/// least two.
fn free_prefix(source: &str) -> String {
    let words: BTreeSet<&str> = source
        .split(|ch: char| !is_ident_continue(ch))
        .chain(KEYWORDS)
        .collect();
    let mut length = 2;
    loop {
        let heads: BTreeSet<String> = words
            .iter()
            .map(|word| word.chars().take(length).collect())
            .collect();
        let all = prefixes(length);
        if let Some(free) = all.into_iter().find(|prefix| !heads.contains(prefix)) {
            return free;
        }
        length += 1;
    }
}

/// Every text of `length` letters, from `zz` to `aa`.
fn prefixes(length: usize) -> Vec<String> {
    (0..length).fold(vec![String::new()], |shorter, _| {
        let with_letters = |text: &String| {
            let letters = ('a'..='z').rev();
            let longer = letters.map(|letter| format!("{text}{letter}"));
            longer.collect::<Vec<_>>()
        };
        shorter.iter().flat_map(with_letters).collect()
    })
}

/// The label of the `break` that stands in for a contract of this kind.
fn label(kind: ContractKind) -> &'static str {
    match kind {
        ContractKind::Requires => "r",
        ContractKind::Ensures => "e",
        ContractKind::Covers => "c",
    }
}

/// Writes the Rust of [`hide`], from the start of the source to its end.
struct Writer<'a> {
    source: &'a str,
    /// Where each line of the source starts.
    line_starts: Vec<usize>,
    prefix: &'a str,
    /// The end of the part of the source that is written.
    at: usize,
    rust: String,
    lines: Vec<usize>,
    stand_ins: Vec<StandIn>,
    usings: Vec<HiddenUsing>,
    with_closures: Vec<HiddenWith>,
}

impl<'a> Writer<'a> {
    fn new(source: &'a str, prefix: &'a str) -> Self {
        let newlines = source.match_indices('\n');
        Self {
            source,
            line_starts: std::iter::once(0)
                .chain(newlines.map(|(at, _)| at + 1))
                .collect(),
            prefix,
            at: 0,
            rust: String::new(),
            lines: vec![1],
            stand_ins: Vec::new(),
            usings: Vec::new(),
            with_closures: Vec::new(),
        }
    }

    /// The line of a position in the source.
    fn line_at(&self, at: usize) -> usize {
        self.line_starts.partition_point(|start| *start <= at)
    }

    /// Copies a part of the source.
    fn copy(&mut self, part: Range<usize>) {
        let first = self.line_at(part.start);
        let text = &self.source[part];
        let newlines = text.matches('\n').count();
        self.lines.extend((1..=newlines).map(|nth| first + nth));
        self.rust.push_str(text);
    }

    /// Copies a part of the source without some parts of it.
    fn copy_without(&mut self, part: Range<usize>, cuts: &[Range<usize>]) {
        let mut from = part.start;
        let inside = |cut: &&Range<usize>| part.start <= cut.start && cut.end <= part.end;
        for cut in cuts.iter().filter(inside) {
            self.copy(from..cut.start);
            from = cut.end;
        }
        self.copy(from..part.end);
    }

    /// Copies whitespace and comments without the comma among them, if there is one.
    fn copy_without_comma(&mut self, part: Range<usize>) {
        let text = &self.source[part.clone()];
        let comments = comments(text);
        let comma = text
            .match_indices(',')
            .map(|(at, _)| at)
            .find(|at| !comments.iter().any(|comment| comment.contains(at)))
            .map(|at| part.start + at..part.start + at + 1);
        self.copy_without(part, comma.as_slice());
    }

    /// Copies the source up to a position.
    fn copy_to(&mut self, end: usize) {
        self.copy(self.at..end);
        self.at = end;
    }

    /// Writes text of its own. Its lines count as the line that it starts on.
    fn write(&mut self, text: &str) {
        let line = self.lines.last().copied().unwrap_or(1);
        let newlines = text.matches('\n');
        self.lines.extend(newlines.map(|_| line));
        self.rust.push_str(text);
    }

    /// Copies the source up to `part`, and writes `text` in the place of that.
    fn replace(&mut self, part: &Range<usize>, text: &str) {
        self.copy_to(part.start);
        self.write(text);
        self.at = part.end;
    }

    /// Returns the name of a new stand-in for the source at a position.
    fn stand_in(&mut self, at: usize, replaces: Replaced) -> String {
        let name = format!("{}{}", self.prefix, self.stand_ins.len());
        let line = self.line_at(at);
        self.stand_ins.push(StandIn { line, replaces });
        name
    }

    /// Writes what the signature has in the place of its clauses: their `where`. Returns its place.
    fn write_gap(&mut self, clauses: &Clauses) -> Range<usize> {
        self.copy_to(clauses.region.start);
        let start = self.rust.len();
        self.write(" ");
        for bounds in &clauses.wheres {
            self.copy(bounds.clone());
            self.write(" ");
        }
        self.at = clauses.region.end;
        start..self.rust.len()
    }

    /// Writes the rest of a function, and the function with its clauses after it.
    fn write_clauses(&mut self, clauses: &Clauses, gap: Range<usize>) {
        self.copy_to(clauses.end);
        let region = &clauses.region;
        let hidden = HiddenClauses {
            clauses: clauses.clone(),
            gap,
            end: self.rust.len(),
        };
        let name = self.stand_in(region.start, Replaced::Clauses(hidden));
        self.rust.push('\n');
        self.lines.push(self.line_at(region.start));
        for attr in &clauses.skip {
            self.write(&format!("{attr} "));
        }
        self.write(&format!("fn {name}( ){{"));
        let mut from = region.start;
        for clause in &clauses.all {
            let at = clause.at();
            self.copy_without(from..at.start, &clauses.wheres);
            match clause {
                Clause::With { .. } => {
                    let name = self.stand_in(at.start, Replaced::With);
                    self.write(&format!("{name};"));
                }
                Clause::Contract { kind, exprs, .. } => self.write_contract(at, *kind, exprs),
            }
            from = at.end;
        }
        self.copy_without(from..region.end, &clauses.wheres);
        self.write("}");
    }

    fn write_contract(&mut self, at: &Range<usize>, kind: ContractKind, exprs: &[Range<usize>]) {
        let is_list = exprs.len() > 1;
        let mut from = at.start + kind.word().len();
        self.write(&format!("break '{}", label(kind)));
        if is_list {
            self.write(" {");
        } else if !self.source[from..].starts_with(char::is_whitespace) {
            self.write(" ");
        }
        for expr in exprs {
            self.copy_without_comma(from..expr.start);
            self.copy(expr.clone());
            self.write(";");
            from = expr.end;
        }
        if is_list {
            self.write("};");
        }
        self.copy_without_comma(from..at.end);
    }
}

/// A row on one line.
fn on_one_line(row: &Row) -> String {
    match row {
        Row::Alias(text) | Row::Verbatim(text) => text.clone(),
        Row::Entries(entries) if entries.is_empty() => "{}".to_string(),
        Row::Entries(entries) => format!("{{ {} }}", entries.join(", ")),
    }
}

/// A piece of the syntax of rsfx, without its layout and without the expressions of its contracts,
/// which `rustfmt` may change (`((x))`).
fn summary(one: &Syntax) -> String {
    let row_text = |row: &Row| {
        let text = on_one_line(row);
        text.split_whitespace().collect::<Vec<_>>().join(" ")
    };
    let clause_text = |clause: &Clause| match clause {
        Clause::With { row, .. } => format!("with {}", row_text(row)),
        Clause::Contract { kind, exprs, .. } => format!("{} {}", kind.word(), exprs.len()),
    };
    match one {
        Syntax::Clauses(clauses) => {
            let all: Vec<String> = clauses.all.iter().map(clause_text).collect();
            all.join("; ")
        }
        Syntax::EffectAlias { row, .. } => format!("type {}", row_text(row)),
        Syntax::Attr(attr) => {
            let args = row_text(&attr.args);
            format!("#[{}] {} {args}", attr.kind.name(), attr.on)
        }
        Syntax::Using { name, .. } => format!("using {name}"),
        Syntax::WithClosure { .. } => "with ||".to_string(),
    }
}

/// The words of the comments of a text, without the characters that mark a comment, each with the
/// position of its comment.
fn comment_words(text: &str) -> Vec<(usize, String)> {
    let mut words = Vec::new();
    for comment in comments(text) {
        let at = comment.start;
        let written = text[comment].split_whitespace();
        let bare = written.map(|word| word.replace(['/', '*', '!'], ""));
        words.extend(bare.filter(|word| !word.is_empty()).map(|word| (at, word)));
    }
    words
}

/// The comments that have none of the [`comment_words`], such as `/* *** */`, each with its
/// position.
fn comments_without_words(text: &str) -> Vec<(usize, &str)> {
    let words = comment_words(text).into_iter();
    let with_words: BTreeSet<usize> = words.map(|(at, _)| at).collect();
    let all = comments(text).into_iter();
    all.filter(|comment| !with_words.contains(&comment.start))
        .map(|comment| (comment.start, &text[comment]))
        .collect()
}

/// The number of the line with this position.
fn line_at(text: &str, at: usize) -> usize {
    1 + text[..at].matches('\n').count()
}

/// The tokens of Rust in the order of the text, without the doc comments.
struct Tokens<'a> {
    text: &'a str,
    all: Vec<Token>,
}

struct Token {
    at: Range<usize>,
    /// For a bracket, the index of the other one of the pair; for any other token, its own.
    partner: usize,
}

impl<'a> Tokens<'a> {
    fn of(text: &'a str) -> Result<Self> {
        let stream: TokenStream = text.parse().map_err(|error: proc_macro2::LexError| {
            anyhow!("line {}: {error}", error.span().start().line)
        })?;
        let mut all = Vec::new();
        flatten(stream, text, &mut all);
        Ok(Self { text, all })
    }

    /// The place of a token; the end of the text if there is no such token.
    fn at(&self, nth: usize) -> Range<usize> {
        let end = self.text.len();
        self.all.get(nth).map_or(end..end, |token| token.at.clone())
    }

    fn text(&self, nth: usize) -> &'a str {
        &self.text[self.at(nth)]
    }

    fn partner(&self, nth: usize) -> usize {
        self.all.get(nth).map_or(nth, |token| token.partner)
    }

    /// The first `;` from `from` on and before `end` that is not inside brackets.
    fn next_semicolon(&self, from: usize, end: usize) -> Option<usize> {
        let mut nth = from;
        while nth < end {
            if self.text(nth) == ";" {
                return Some(nth);
            }
            nth = self.partner(nth) + 1;
        }
        None
    }

    /// The `fn` of the function whose signature ends before the token `stop`.
    fn function_before(&self, stop: usize) -> Option<usize> {
        let mut nth = stop;
        loop {
            let before = nth.checked_sub(1)?;
            nth = self.partner(before);
            if nth > before {
                // The bracket around the function.
                return None;
            }
            // `fn(u32)` is a type.
            if self.text(nth) == "fn" && self.text(nth + 1).starts_with(is_ident_continue) {
                return Some(nth);
            }
        }
    }

    /// Where each identifier, keyword and number starts.
    fn words(&self) -> impl Iterator<Item = usize> {
        let starts = self.all.iter().map(|token| token.at.start);
        starts.filter(move |at| self.text[*at..].starts_with(is_ident_continue))
    }

    /// Returns the line of the text before formatting, `before`, that a line of this text comes
    /// from: the first word of the line has as many words before it in both. The line is near the
    /// right one if the formatter sorted some declarations.
    fn line_in(&self, before: &Tokens, line: usize) -> usize {
        let lines = self.text.split_inclusive('\n');
        let start: usize = lines.take(line.saturating_sub(1)).map(str::len).sum();
        let count = self.words().take_while(|at| *at < start).count();
        let word = before.words().nth(count).or_else(|| before.words().last());
        word.map_or(1, |at| line_at(before.text, at))
    }

    /// The text of the line of a position, up to that position.
    fn line_before(&self, at: usize) -> &'a str {
        let before = &self.text[..at];
        before.rsplit('\n').next().unwrap_or(before)
    }
}

fn flatten(stream: TokenStream, text: &str, all: &mut Vec<Token>) {
    for tree in stream {
        let at = tree.span().byte_range();
        // `proc_macro2` converts a doc comment into an attribute whose tokens have its position.
        let start = &text[at.start..];
        if start.starts_with("//") || start.starts_with("/*") {
            continue;
        }
        let nth = all.len();
        let TokenTree::Group(group) = tree else {
            all.push(Token { at, partner: nth });
            continue;
        };
        all.push(Token {
            at: at.start..at.start + 1,
            partner: nth,
        });
        flatten(group.stream(), text, all);
        all[nth].partner = all.len();
        all.push(Token {
            at: at.end - 1..at.end,
            partner: nth,
        });
    }
}

/// A part of a text, and what replaces it.
type Edit = (Range<usize>, String);

/// Returns a part of a text with the edits in it, or `None` if two of them overlap.
fn edited(text: &str, part: Range<usize>, mut edits: Vec<Edit>) -> Option<String> {
    edits.sort_by_key(|(at, _)| (at.start, at.end));
    let mut out = String::new();
    let mut from = part.start;
    for (at, new) in &edits {
        out.push_str(text.get(from..at.start)?);
        out.push_str(new);
        from = at.end;
    }
    out.push_str(text.get(from..part.end)?);
    Some(out)
}

/// The whitespace at the start of a line.
fn indent_of(line: &str) -> &str {
    &line[..line.len() - line.trim_start().len()]
}

impl LineStyle {
    fn width(&self, text: &str) -> usize {
        let columns = |ch: char| if ch == '\t' { self.tab_spaces } else { 1 };
        text.chars().map(columns).sum()
    }

    /// Whether `text` fits after `before` on its line, with `after` more columns after it.
    fn fits(&self, before: &str, text: &str, after: usize) -> bool {
        self.width(before) + self.width(text) + after <= self.max_width
    }

    /// Entries on lines of their own, between brackets. `before` is the text of the line before
    /// them.
    fn split(&self, open: &str, entries: &[String], close: &str, before: &str) -> String {
        let indent = indent_of(before);
        let step = &self.indent;
        let lines: String = entries
            .iter()
            .map(|entry| format!("{indent}{step}{entry},\n"))
            .collect();
        format!("{open}\n{lines}{indent}{close}")
    }

    /// The effects of a `with` or an alias, after `before` and with `after` more columns after them.
    fn row(&self, row: &Row, before: &str, after: usize) -> String {
        let line = on_one_line(row);
        match row {
            Row::Entries(entries) if !entries.is_empty() && !self.fits(before, &line, after) => {
                self.split("{", entries, "}", before)
            }
            _ => line,
        }
    }

    /// An attribute, after `before`.
    fn attr(&self, attr: &RowAttr, before: &str) -> String {
        let entries = match &attr.args {
            Row::Alias(text) | Row::Verbatim(text) => return text.clone(),
            Row::Entries(entries) => entries,
        };
        let open = format!("#[{}(", attr.kind.name());
        let line = format!("{open}{})]", entries.join(", "));
        // A `,` after a transition would be part of the name of its state.
        let is_one = entries.is_empty() || attr.kind == RowAttrKind::Transition;
        if is_one || self.fits(before, &line, 0) {
            line
        } else {
            self.split(&open, entries, ")]", before)
        }
    }
}

impl Hidden {
    /// The Rust to format.
    pub fn rust(&self) -> &str {
        &self.rust
    }

    /// Returns the line of the source that a line of [`Hidden::rust`] comes from.
    pub fn source_line(&self, line: usize) -> usize {
        let known = line.checked_sub(1).and_then(|nth| self.lines.get(nth));
        known.or(self.lines.last()).copied().unwrap_or(1)
    }

    /// Replaces the stand-ins in the formatted Rust with the syntax of rsfx, laid out.
    pub fn restore(&self, formatted: &str, style: &LineStyle) -> Result<String> {
        let output = Tokens::of(formatted)
            .map_err(|error| anyhow!("cannot read the output of `rustfmt`: {error}"))?;
        let places = self.places(&output)?;
        let mut edits = Vec::new();
        self.restore_usings(&output, &mut edits)?;
        self.restore_with_closures(&output, &mut edits)?;
        for (number, (stand_in, &nth)) in self.stand_ins.iter().zip(&places).enumerate() {
            let restored = match &stand_in.replaces {
                Replaced::Clauses(hidden) => {
                    self.restore_clauses(&output, nth, number, hidden, style)
                }
                Replaced::With => Some(Vec::new()),
                Replaced::EffectAlias {
                    at,
                    row,
                    has_semicolon,
                } => self.restore_alias(&output, nth, at, row, *has_semicolon, style),
                Replaced::Attr(attr) => self.restore_attr(&output, nth, attr, style),
            };
            edits.extend(restored.ok_or_else(|| stand_in.misplaced())?);
        }
        let restored = edited(formatted, 0..formatted.len(), edits)
            .ok_or_else(|| anyhow!("cannot restore the output of `rustfmt`: its parts overlap"))?;
        self.check_rust(&output)?;
        self.check_comments(&restored)?;
        self.check_syntax(&output, &restored)?;
        let is_windows = match style.newline {
            Newline::Auto => self.has_crlf,
            Newline::Unix => false,
            Newline::Windows => true,
        };
        Ok(if is_windows {
            restored.replace('\n', "\r\n")
        } else {
            restored
        })
    }

    /// The number in the name of a stand-in.
    fn number(&self, word: &str) -> Option<usize> {
        let digits = word.strip_prefix(&self.prefix)?;
        let is_number = digits.chars().all(|ch| ch.is_ascii_digit());
        digits.parse().ok().filter(|_| is_number)
    }

    /// The token of each stand-in, by its number.
    fn places(&self, output: &Tokens) -> Result<Vec<usize>> {
        let mut found: Vec<Vec<usize>> = vec![Vec::new(); self.stand_ins.len()];
        for nth in 0..output.all.len() {
            let name = output.text(nth);
            if let Some(number) = self.number(name) {
                let Some(places) = found.get_mut(number) else {
                    bail!("the output of `rustfmt` has an unknown name `{name}`");
                };
                places.push(nth);
            }
        }
        let once = |(stand_in, places): (&StandIn, &Vec<usize>)| match places.as_slice() {
            [place] => Ok(*place),
            _ => Err(stand_in.misplaced()),
        };
        self.stand_ins.iter().zip(&found).map(once).collect()
    }

    fn restore_usings(&self, output: &Tokens, edits: &mut Vec<Edit>) -> Result<()> {
        let is_using = |nth: &usize| {
            let name = output.text(*nth).strip_prefix(&self.prefix);
            name.is_some_and(|name| {
                name.chars().all(is_ident_continue)
                    && name.starts_with(|ch: char| !ch.is_ascii_digit())
            })
        };
        let mut found = (0..output.all.len()).filter(is_using);
        for using in &self.usings {
            let moved = || misplaced(using.line, &format!("this `using {}`", using.name));
            let name = found.next().ok_or_else(moved)?;
            let before = |by: usize| name.checked_sub(by).map_or("", |nth| output.text(nth));
            let word = if before(1) == "mut" { 2 } else { 1 };
            if output.text(name) != using.stand_in || before(word) != "let" {
                return Err(moved());
            }
            edits.push((output.at(name - word), "using".to_string()));
            edits.push((output.at(name), using.name.clone()));
        }
        if let Some(name) = found.next().map(|nth| output.text(nth)) {
            bail!("the output of `rustfmt` has an unknown name `{name}`");
        }
        Ok(())
    }

    /// `move` is a keyword, so nothing else can have the same text, and a stand-in is identified by
    /// how many come before it.
    fn restore_with_closures(&self, output: &Tokens, edits: &mut Vec<Edit>) -> Result<()> {
        let Some(first) = self.with_closures.first() else {
            return Ok(());
        };
        let moves = |tokens: &Tokens| -> Vec<Range<usize>> {
            let all = 0..tokens.all.len();
            all.filter(|nth| tokens.text(*nth) == "move")
                .map(|nth| tokens.at(nth))
                .collect()
        };
        let hidden = Tokens::of(&self.rust)?;
        let (before, after) = (moves(&hidden), moves(output));
        if before.len() != after.len() {
            return Err(misplaced(first.line, "this `with` closure"));
        }
        for with in &self.with_closures {
            let same = before.iter().zip(&after);
            let mut same = same.filter(|(before, _)| before.start == with.move_at);
            let Some((_, place)) = same.next() else {
                return Err(misplaced(with.line, "this `with` closure"));
            };
            edits.push((place.clone(), "with".to_string()));
        }
        Ok(())
    }

    fn restore_alias(
        &self,
        output: &Tokens,
        nth: usize,
        source: &Range<usize>,
        row: &Row,
        has_semicolon: bool,
        style: &LineStyle,
    ) -> Option<Vec<Edit>> {
        let has_brackets = output.text(nth + 1) == "<" && output.text(nth + 2) == ">";
        let last = if has_brackets { nth + 2 } else { nth };
        let at = output.at(nth).start..output.at(last).end;
        let semicolon = last + 1;
        if output.text(semicolon) != ";" {
            return None;
        }
        let is_unformatted = output.text[at.clone()] == format!("{}< >", output.text(nth));
        let text = if is_unformatted {
            self.source[source.clone()].to_string()
        } else {
            let before = output.line_before(at.start);
            style.row(row, before, usize::from(has_semicolon))
        };
        let mut edits = vec![(at, text)];
        if !has_semicolon {
            edits.push((output.at(semicolon), String::new()));
        }
        Some(edits)
    }

    fn restore_attr(
        &self,
        output: &Tokens,
        nth: usize,
        attr: &RowAttr,
        style: &LineStyle,
    ) -> Option<Vec<Edit>> {
        let hash = nth.checked_sub(2)?;
        if [hash, hash + 1, nth + 1].map(|nth| output.text(nth)) != ["#", "[", "]"] {
            return None;
        }
        let at = output.at(hash).start..output.at(nth + 1).end;
        let is_unformatted = output.text[at.clone()] == format!("#[ {} ]", output.text(nth));
        let text = if is_unformatted {
            self.source[attr.at.clone()].to_string()
        } else {
            style.attr(attr, output.line_before(at.start))
        };
        Some(vec![(at, text)])
    }

    /// Moves the clauses from the function that stands in for them, whose name is the token `nth`,
    /// to the function before it.
    fn restore_clauses(
        &self,
        output: &Tokens,
        nth: usize,
        number: usize,
        hidden: &HiddenClauses,
        style: &LineStyle,
    ) -> Option<Vec<Edit>> {
        let mut start = nth.checked_sub(1)?;
        let open = nth + 3;
        if [start, nth + 1, nth + 2, open].map(|nth| output.text(nth)) != ["fn", "(", ")", "{"] {
            return None;
        }
        // Its attributes.
        while let Some(bracket) = start.checked_sub(1).filter(|nth| output.text(*nth) == "]") {
            let hash = output.partner(bracket).checked_sub(1)?;
            if output.text(hash) != "#" {
                return None;
            }
            start = hash;
        }
        let last = start.checked_sub(1)?;
        let end = output.at(last).end;
        let close = output.partner(open);
        let mut edits = vec![(end..output.at(close).end, String::new())];

        let is_unformatted = output.text[output.at(nth + 1).end..output.at(nth + 2).start] == *" ";
        if is_unformatted {
            // So is the function that has the clauses.
            let rust = &self.rust[hidden.gap.start..hidden.end];
            let gap = end.checked_sub(rust.len())?;
            if output.text.get(gap..end)? != rust {
                return None;
            }
            let source = &self.source[hidden.clauses.region.clone()];
            edits.push((gap..gap + hidden.gap.len(), source.to_string()));
            return Some(edits);
        }

        // The `{` or the `;` after the signature.
        let stop = match output.text(last) {
            "}" => output.partner(last),
            ";" => last,
            _ => return None,
        };
        let signature = output.at(output.function_before(stop)?).start;
        let stop = output.at(stop);
        let signature_end = output.text[..stop.start].trim_end().len();
        let gap = signature_end..stop.start;
        let body = &output.text[stop.start..end];
        let line = output.line_before(signature);
        let head = format!("{line}{}", &output.text[signature..signature_end]);
        // The width of what follows a `with` on the line of the signature.
        let after = match body {
            ";" => 1,
            "{}" => " {}".len(),
            _ => " {".len(),
        };
        if let Some(with) = self.with_on_the_line(&hidden.clauses, &head, after, style) {
            let space = if body == ";" { "" } else { " " };
            edits.push((gap, format!(" {with}{space}")));
            return Some(edits);
        }

        let indent = indent_of(line);
        let (lines, ends_in_comment) =
            self.clause_lines(output, open, number, &hidden.clauses, body == ";", style)?;
        // The body starts on a line of its own, and so does a `;` that would be in a comment.
        let own_line = format!("\n{indent}");
        let before_stop = if body == ";" && !ends_in_comment {
            ""
        } else {
            own_line.as_str()
        };
        let clauses = if lines.starts_with('\n') {
            format!("{lines}{before_stop}")
        } else {
            let lines = lines.trim_start();
            format!("{own_line}{}{lines}{before_stop}", style.indent)
        };
        edits.push((gap, clauses));
        if body == "{}" {
            edits.push((stop.end..stop.end, own_line));
        }
        Some(edits)
    }

    /// The only clause of a function, if it is a `with` that stays on the line of the signature.
    /// `head` is that line, and `after` the width of what follows the clause.
    fn with_on_the_line(
        &self,
        clauses: &Clauses,
        head: &str,
        after: usize,
        style: &LineStyle,
    ) -> Option<String> {
        let [Clause::With { row, .. }] = clauses.all.as_slice() else {
            return None;
        };
        let region = &self.source[clauses.region.clone()];
        let has_line_breaks = head.contains('\n') || matches!(row, Row::Verbatim(_));
        if has_line_breaks || !clauses.wheres.is_empty() || !comments(region).is_empty() {
            return None;
        }
        let with = format!("with {}", on_one_line(row));
        // The space before it.
        style.fits(head, &with, 1 + after).then_some(with)
    }

    /// Returns the statements of the function that stands in for some clauses as these clauses, and
    /// whether a comment follows the last one. Its `{` is the token `open`, and its number `number`.
    /// `has_semicolon`: the function has a `;` in the place of a body.
    fn clause_lines(
        &self,
        output: &Tokens,
        open: usize,
        number: usize,
        clauses: &Clauses,
        has_semicolon: bool,
        style: &LineStyle,
    ) -> Option<(String, bool)> {
        let close = output.partner(open);
        let inside = output.at(open).end..output.at(close).start;
        let after_last = output.at(close.checked_sub(1)?).end..inside.end;
        let ends_in_comment = !output.text[after_last].trim().is_empty();
        let mut edits: Vec<Edit> = Vec::new();
        let mut at = open + 1;
        // The stand-ins of the `with` clauses have the next numbers.
        let mut with_number = number + 1;
        for clause in &clauses.all {
            let start = output.at(at).start;
            match clause {
                Clause::With { row, .. } => {
                    let is_with = self.number(output.text(at)) == Some(with_number);
                    if !is_with || output.text(at + 1) != ";" {
                        return None;
                    }
                    with_number += 1;
                    let before = format!("{}with ", output.line_before(start));
                    // The `;` follows the last clause on its line.
                    let is_last = at + 2 == close;
                    let after = usize::from(is_last && has_semicolon && !ends_in_comment);
                    let text = format!("with {}", style.row(row, &before, after));
                    edits.push((start..output.at(at + 1).end, text));
                    at += 2;
                }
                Clause::Contract { kind, exprs, .. } => {
                    let first = at + 3;
                    let expected = ["break", "'", label(*kind)];
                    if [at, at + 1, at + 2].map(|nth| output.text(nth)) != expected {
                        return None;
                    }
                    let semicolon = output.next_semicolon(first, close)?;
                    let word = kind.word().to_string();
                    if exprs.len() > 1 {
                        let list_end = output.partner(first);
                        if output.text(first) != "{" || list_end + 1 != semicolon {
                            return None;
                        }
                        edits.push((start..output.at(first).end, word));
                        let mut from = first + 1;
                        for _ in exprs {
                            let separator = output.next_semicolon(from, list_end)?;
                            edits.push((output.at(separator), ",".to_string()));
                            from = separator + 1;
                        }
                        if from != list_end {
                            return None;
                        }
                        let kept = output.text[..output.at(list_end).start].trim_end().len();
                        edits.push((kept..output.at(semicolon).end, String::new()));
                    } else {
                        edits.push((start..output.at(at + 2).end, word));
                        edits.push((output.at(semicolon), String::new()));
                    }
                    at = semicolon + 1;
                }
            }
        }
        if at != close {
            return None;
        }
        let lines = edited(output.text, inside, edits)?;
        Some((lines.trim_end().to_string(), ends_in_comment))
    }

    /// Checks that the restored text has the comments of the source: `rustfmt` drops some, such as
    /// one between the `)` and the `->` of a signature.
    fn check_comments(&self, restored: &str) -> Result<()> {
        let mut left: BTreeMap<String, usize> = BTreeMap::new();
        for (_, word) in comment_words(restored) {
            *left.entry(word).or_default() += 1;
        }
        let dropped = |at: usize, text: &str| {
            let line = line_at(&self.source, at);
            anyhow!(
                "line {line}: `rustfmt` would drop this comment (`{text}`): move it to a line of its own"
            )
        };
        let words = comment_words(&self.source);
        for (at, word) in &words {
            match left.get_mut(word).filter(|count| **count > 0) {
                Some(count) => *count -= 1,
                None => return Err(dropped(*at, word)),
            }
        }
        if let Some((word, _)) = left.iter().find(|(_, count)| **count > 0) {
            let first = words.iter().find(|(_, known)| known == word);
            let line = first.map_or(1, |(at, _)| line_at(&self.source, *at));
            bail!("line {line}: `rustfmt` would repeat a comment (`{word}`)");
        }

        let before = comments_without_words(&self.source);
        let after = comments_without_words(restored);
        if after.len() < before.len() {
            let pairs = before.iter().zip(&after);
            let same = pairs.take_while(|(one, other)| one.1 == other.1).count();
            if let Some((at, text)) = before.get(same) {
                return Err(dropped(*at, text));
            }
        }
        Ok(())
    }

    /// Checks that the restored text has the same syntax of rsfx as the source, and that hiding it
    /// gives the formatted Rust again, except for the layout.
    fn check_syntax(&self, output: &Tokens, restored: &str) -> Result<()> {
        let again = hide_with(restored.to_string(), self.prefix.clone())
            .map_err(|error| anyhow!("cannot read the formatted text again: {error}"))?;
        let mut left: Vec<&(usize, String)> = again.summaries.iter().collect();
        for (line, text) in &self.summaries {
            // The order may differ: `rustfmt` sorts the `mod` declarations, with their attributes.
            let Some(same) = left.iter().position(|(_, other)| other == text) else {
                bail!("line {line}: formatting would change this syntax of rsfx: `{text}`");
            };
            left.swap_remove(same);
        }
        if let Some((line, text)) = left.into_iter().min() {
            let line = Tokens::of(restored)?.line_in(&Tokens::of(&self.source)?, *line);
            bail!("line {line}: formatting would add syntax of rsfx: `{text}`");
        }

        let tokens = Tokens::of(&again.rust)
            .map_err(|error| anyhow!("cannot read the formatted text again: {error}"))?;
        let (before, after) = (self.unnumbered(output), self.unnumbered(&tokens));
        let pairs = before.iter().zip(&after);
        let same = pairs.take_while(|(one, other)| one.1 == other.1).count();
        if same == before.len() && same == after.len() {
            return Ok(());
        }
        // The nearest stand-in before the difference.
        let number = before[..same].iter().rev().find_map(|(number, _)| *number);
        let stand_in = number.and_then(|number| self.stand_ins.get(number));
        let line = stand_in.map_or(1, |stand_in| stand_in.line);
        bail!("line {line}: formatting would change the program at or after this line")
    }

    /// Checks that the output is valid Rust, also where rsfx copies the text without reading it, such
    /// as in a `const`. `rustfmt` writes a second `,` before a comment that follows the arm of a
    /// `match`. In the arguments of a macro, only that is found.
    fn check_rust(&self, output: &Tokens) -> Result<()> {
        let rust = Tokens::of(&self.rust)?;
        let doubled = |tokens: &Tokens| -> Vec<usize> {
            let is_comma = |nth: usize| tokens.text(nth) == ",";
            let all = 1..tokens.all.len();
            all.filter(|nth| is_comma(nth - 1) && is_comma(*nth))
                .map(|nth| tokens.at(nth).start)
                .collect()
        };
        let (before, after) = (doubled(&rust), doubled(output));
        let line = if after.len() > before.len() {
            after.first().map(|at| line_at(output.text, *at))
        } else {
            let invalid = syn::parse_file(output.text).err();
            // `syn` may not know a syntax that `rustfmt` does.
            let invalid = invalid.filter(|_| syn::parse_file(&self.rust).is_ok());
            invalid.map(|error| error.span().start().line)
        };
        let Some(line) = line else {
            return Ok(());
        };
        let line = self.source_line(output.line_in(&rust, line));
        bail!(
            "line {line}: `rustfmt` returned code that is not valid Rust for the code near this line"
        )
    }

    /// The texts of the tokens, with an empty one for each stand-in, whose number is returned with
    /// it: `rustfmt` may sort the `mod` declarations that have one, and removes a `< >`.
    fn unnumbered<'a>(&self, tokens: &Tokens<'a>) -> Vec<(Option<usize>, &'a str)> {
        let mut texts = Vec::new();
        let mut nth = 0;
        while nth < tokens.all.len() {
            let text = tokens.text(nth);
            let number = self.number(text);
            texts.push((number, if number.is_some() { "" } else { text }));
            nth += 1;
            let has_brackets = tokens.text(nth) == "<" && tokens.text(nth + 1) == ">";
            if number.is_some() && has_brackets {
                nth += 2;
            }
        }
        texts
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn style() -> LineStyle {
        LineStyle {
            max_width: 100,
            tab_spaces: 4,
            indent: "    ".to_string(),
            newline: Newline::Auto,
        }
    }

    const HALF: &str = "pub fn half(n:u32)->u32 with {}
requires n>0
ensures result<n { n/2 }
";

    /// `HALF` as `rustfmt` returns its Rust.
    const HALF_FORMATTED: &str = "pub fn half(n: u32) -> u32 {
    n / 2
}
fn zz0() {
    zz1;
    break 'r n > 0;
    break 'e result < n;
}
";

    #[test]
    fn the_clauses_of_a_function_become_a_function_after_it() {
        let hidden = hide(HALF).unwrap();
        assert_eq!(
            hidden.rust(),
            "pub fn half(n:u32)->u32 { n/2 }
fn zz0( ){ zz1;
break 'r n>0;
break 'e result<n; }
"
        );
        // The body is on line 3 of the source, but the line starts with the signature.
        let lines = [1, 2, 3, 4].map(|line| hidden.source_line(line));
        assert_eq!(lines, [1, 1, 2, 3]);
        assert_eq!(
            hidden.restore(HALF_FORMATTED, &style()).unwrap(),
            "pub fn half(n: u32) -> u32
    with {}
    requires n > 0
    ensures result < n
{
    n / 2
}
"
        );
    }

    #[test]
    fn every_other_syntax_becomes_rust_in_its_place() {
        let source = "#[allow_effects(A,mut B)]
mod m;
type W = { A }
fn f() { using mut r#A = a; g(with |x| x, move || 1); using B=b; }
";
        assert_eq!(
            hide(source).unwrap().rust(),
            "#[ zz0 ]
mod m;
type W = zz1< >;
fn f() { let mut zz__A = a; g(move |x| x, move || 1); let zzB=b; }
"
        );
    }

    /// No stand-in may be missing, repeated or changed, whatever the formatter does.
    #[test]
    fn a_stand_in_that_does_not_come_back_once_at_its_place_is_an_error() {
        let restore = |from: &str, to: &str| {
            let changed = HALF_FORMATTED.replacen(from, to, 1);
            assert_ne!(changed, HALF_FORMATTED);
            let restored = hide(HALF).unwrap().restore(&changed, &style());
            restored.unwrap_err().to_string()
        };
        let moved =
            |what: &str| format!("line 1: cannot format {what}: `rustfmt` moved or changed it");
        assert_eq!(restore("    zz1;\n", ""), moved("this `with`"));
        assert_eq!(restore("zz1;", "zz1; zz1;"), moved("this `with`"));
        for (from, to) in [
            ("zz1;", "(zz1);"),
            ("break 'r n > 0;", ""),
            ("break 'r n > 0;", "break 'r n > 0; break 'r n > 0;"),
            ("break 'r n > 0;", "break 'e n > 0;"),
            ("fn zz0()", "fn one() {} static A: u8 = zz0;"),
        ] {
            let error = restore(from, to);
            assert_eq!(error, moved("the clauses of this function"), "{from} {to}");
        }
        assert_eq!(
            restore("zz1;", "zz1; zz7;"),
            "the output of `rustfmt` has an unknown name `zz7`"
        );
    }

    #[test]
    fn a_closure_or_a_using_that_does_not_come_back_is_an_error() {
        let source = "fn f() {\n    using A = a;\n    g(with || 1);\n}\n";
        let rust = "fn f() {\n    let zzA = a;\n    g(move || 1);\n}\n";
        let hidden = hide(source).unwrap();
        assert_eq!(hidden.rust(), rust);
        assert_eq!(hidden.restore(rust, &style()).unwrap(), source);
        for (from, to, line, what) in [
            ("let zzA = a;", "", 2, "`using A`"),
            ("let zzA", "let (zzA)", 2, "`using A`"),
            ("move ||", "||", 3, "`with` closure"),
        ] {
            let restored = hidden.restore(&rust.replace(from, to), &style());
            let text = restored.unwrap_err().to_string();
            let expected = format!("line {line}: cannot format this {what}:");
            assert!(text.starts_with(&expected), "{text}");
        }
    }

    #[test]
    fn a_comment_that_the_formatter_drops_is_an_error() {
        let hidden = hide("fn f() {}\nfn a() /* one */ -> u32 { 1 }\n").unwrap();
        let dropped = "fn f() {}\nfn a() -> u32 {\n    1\n}\n";
        assert_eq!(
            hidden.restore(dropped, &style()).unwrap_err().to_string(),
            "line 2: `rustfmt` would drop this comment (`one`): move it to a line of its own"
        );
    }

    #[test]
    fn a_comment_without_words_that_the_formatter_drops_is_an_error() {
        let source = "//\nfn f() {}\nfn a() /* *** */ -> u32 { 1 }\n//\nfn b() {}\n//////\n";
        let hidden = hide(source).unwrap();
        let dropped =
            "//\nfn f() {}\nfn a() -> u32 {\n    1\n}\n//\nfn b() {}\n//////\n".to_string();
        assert_eq!(
            hidden.restore(&dropped, &style()).unwrap_err().to_string(),
            "line 3: `rustfmt` would drop this comment (`/* *** */`): move it to a line of its own"
        );
        let kept = dropped.replace("a() ->", "a() /* *** */ ->");
        assert_eq!(hidden.restore(&kept, &style()).unwrap(), kept);
    }

    /// `rustfmt` 1.9.0 returns this text for this program.
    #[test]
    fn invalid_rust_from_the_formatter_is_an_error_with_a_line_of_the_source() {
        let source = "fn g() with {} {}
fn f(x: Option<T>) -> u32 {
    match x { Some(T { id /* one */ }) => id, /* two */ None => 0 }
}
";
        let formatted = "fn g() {}
fn zz0() {
    zz1;
}
fn f(x: Option<T>) -> u32 {
    match x {
        Some(T { id /* one */ }) => id,
        , /* two */ None => 0,
    }
}
";
        let restored = hide(source).unwrap().restore(formatted, &style());
        assert_eq!(
            restored.unwrap_err().to_string(),
            "line 3: `rustfmt` returned code that is not valid Rust for the code near this line"
        );
    }

    #[test]
    fn syntax_that_the_formatter_adds_is_an_error_with_a_line_of_the_source() {
        // With the space, it is not read as an attribute of rsfx.
        let source = "fn f() { g(1) }\n#[ allow_effects(Clock) ]\nmod a {}\n";
        let added = "fn f() {\n    g(1)\n}\n#[allow_effects(Clock)]\nmod a {}\n";
        let restored = hide(source).unwrap().restore(added, &style());
        let error = restored.unwrap_err().to_string();
        assert!(
            error.starts_with("line 2: formatting would add syntax of rsfx: `#[allow_effects]"),
            "{error}"
        );
    }

    #[test]
    fn the_prefix_is_longer_if_the_source_has_every_shorter_one() {
        assert_eq!(free_prefix("fn zz_top() {}"), "zy");
        assert_eq!(free_prefix("\"zz\" // zy"), "zx");
        let taken: Vec<String> = prefixes(2);
        assert_eq!(taken.len(), 26 * 26);
        assert_eq!(free_prefix(&taken.join(" ")), "zzz");
    }

    #[test]
    fn the_newlines_of_a_source_are_kept_unless_the_style_names_one() {
        let source = "fn f() with {} {\r\n    g(\"a\");\r\n}\r\n";
        let formatted = "fn f() {\n    g(\"a\");\n}\nfn zz0() {\n    zz1;\n}\n";
        let restore = |source: &str, newline: Newline| {
            let style = LineStyle { newline, ..style() };
            hide(source).unwrap().restore(formatted, &style).unwrap()
        };
        let unix = source.replace("\r\n", "\n");
        assert_eq!(restore(source, Newline::Auto), source);
        assert_eq!(restore(source, Newline::Unix), unix);
        assert_eq!(restore(&unix, Newline::Auto), unix);
        assert_eq!(restore(&unix, Newline::Windows), source);
    }
}
