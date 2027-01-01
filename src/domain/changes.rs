//! The source edits that lower each piece of a program to Rust.
//!
//! One Rust source serves every configuration of a program. So an edit must be the same in every
//! configuration that contains its piece, and conflicting edits are rejected:
//!
//! ```text
//! #[cfg(unix)]       use port::run;      in this configuration    run()  ->  run(log)
//! #[cfg(not(unix))]  use quiet::run;     in the other one         run()
//! ```
//!
//! Code that only one configuration contains is edited as that configuration requires.

use std::borrow::Cow;
use std::collections::BTreeMap;

use crate::domain::ast::{Item, Program};
use crate::domain::cfg::CfgSet;
use crate::domain::cfg_strip::methods_on;
use crate::domain::flow::{Edits, analyze};
use crate::domain::symbols::{Placed, Symbols, submodule};

/// Which part of an item.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Part {
    /// The whole item, except the functions that rsfx parses.
    Whole,
    /// The default body of an operation that has a `with`, identified by where its parameters end.
    Default(usize),
    /// A member of an `impl` that is not a method, by its index among these members.
    Member(usize),
    /// A method, by its index among the methods.
    Method(usize),
}

/// Identifies a piece of code: the index of each item on the path to it, and the part of the last.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PieceId {
    items: Vec<usize>,
    part: Part,
}

/// The edits of every piece.
#[derive(Debug, Default)]
pub struct Changes(BTreeMap<PieceId, Edits>);

impl Changes {
    /// The edits of a program without `#[cfg(..)]` processing.
    pub fn of(program: &Program, symbols: &Symbols) -> Self {
        let pieces = edits_of(program, program, None, symbols).into_iter();
        Self(pieces.map(|(id, piece)| (id, piece.edits)).collect())
    }

    pub fn at(&self, items: &[usize], part: Part) -> Cow<'_, Edits> {
        let items = items.to_vec();
        self.0
            .get(&PieceId { items, part })
            .map_or_else(Cow::default, Cow::Borrowed)
    }
}

/// The edits that one configuration requires for a piece.
#[derive(Debug)]
pub struct PieceEdits {
    /// The text, with blanks for removed code.
    text: String,
    edits: Edits,
}

/// The edits of each piece in one configuration. `stripped` is `original` in that configuration.
pub fn edits_of(
    original: &Program,
    stripped: &Program,
    on: Option<&CfgSet>,
    symbols: &Symbols,
) -> BTreeMap<PieceId, PieceEdits> {
    let mut collector = Collector {
        on,
        symbols,
        items: Vec::new(),
        out: BTreeMap::new(),
    };
    collector.program(original, stripped, "");
    collector.out
}

struct Collector<'a> {
    on: Option<&'a CfgSet>,
    symbols: &'a Symbols,
    items: Vec<usize>,
    out: BTreeMap<PieceId, PieceEdits>,
}

impl Collector<'_> {
    fn program(&mut self, original: &Program, stripped: &Program, module: &str) {
        let items = original.items.iter().zip(&stripped.items);
        for (at, (original, stripped)) in items.enumerate() {
            self.items.push(at);
            self.item(original, stripped, module);
            self.items.pop();
        }
    }

    fn put(&mut self, part: Part, text: &str, edits: Edits) {
        let items = self.items.clone();
        let text = text.to_string();
        self.out
            .insert(PieceId { items, part }, PieceEdits { text, edits });
    }

    /// The body of a function that rsfx parses.
    fn function(&mut self, part: Part, placed: Placed<'_>) {
        // The parser rejects a body that cannot be parsed.
        let edits = analyze(&placed, self.symbols).map_or_else(
            |_| Edits::new(),
            |mut analysis| {
                analysis.edits.append(&mut analysis.moves);
                analysis.edits
            },
        );
        self.put(part, &placed.func.body, edits);
    }

    /// Verbatim Rust: the edits for the destructuring of linear structs in it.
    fn raw(&mut self, part: Part, text: &str, line: usize, module: &str) {
        let mut all = Edits::new();
        for placed in self.symbols.functions_in_raw(text, line, module) {
            let Some(base) = placed.raw_at else { continue };
            let Ok(analysis) = analyze(&placed, self.symbols) else {
                continue;
            };
            let moves = analysis.moves.into_iter();
            all.extend(moves.map(|((start, end, about), text)| {
                ((base + start, base + end, base + about), text)
            }));
        }
        self.put(part, text, all);
    }

    fn item(&mut self, original: &Item, stripped: &Item, module: &str) {
        let symbols = self.symbols;
        match stripped {
            Item::ModInline { name, program, .. } => {
                if let Item::ModInline {
                    program: original, ..
                } = original
                {
                    self.program(original, program, &submodule(module, name.key()));
                }
            }
            Item::Function(func) => self.function(Part::Whole, Placed::function(func, module)),
            Item::RawRust { text, span, .. } => self.raw(Part::Whole, text, span.line, module),
            Item::EffectTrait(decl) => {
                self.raw(Part::Whole, &decl.raw_trait, decl.span.line, module);
                for method in decl.methods.iter().filter(|method| method.declares) {
                    if let Some(placed) = symbols.default_method_placed(decl, method, module) {
                        self.function(Part::Default(method.params_end), placed);
                    }
                }
            }
            Item::ImplBlock(block) => {
                for (nth, member) in block.raw_items.iter().enumerate() {
                    let text = in_impl(&member.text);
                    self.raw(Part::Member(nth), &text, member.span.line, module);
                }
                // The removed methods are not in the stripped block, but they keep their index.
                let methods: Vec<usize> = match (self.on, original) {
                    (Some(on), Item::ImplBlock(original)) => {
                        methods_on(original, on).map(|(nth, _)| nth).collect()
                    }
                    _ => (0..block.methods.len()).collect(),
                };
                let placed = symbols.methods_of(block, module);
                for (nth, placed) in methods.into_iter().zip(placed) {
                    self.function(Part::Method(nth), placed);
                }
            }
            _ => {}
        }
    }
}

/// The prefix that makes a member of an `impl` parse as an item.
pub const IN_IMPL: &str = "impl T {";

/// A member of an `impl` wrapped in an `impl` block.
pub fn in_impl(member: &str) -> String {
    format!("{IN_IMPL}{member}}}")
}

/// A piece of a program that may be edited.
struct Piece<'a> {
    id: PieceId,
    /// The name that diagnostics use for it.
    name: &'a str,
    file: Option<&'a str>,
    line: usize,
    text: Cow<'a, str>,
}

fn pieces(program: &Program) -> Vec<Piece<'_>> {
    fn walk<'a>(
        program: &'a Program,
        within: Option<&'a str>,
        above: &mut Vec<usize>,
        out: &mut Vec<Piece<'a>>,
    ) {
        let file = program.file.as_deref().or(within);
        for (at, item) in program.items.iter().enumerate() {
            above.push(at);
            let items = above.clone();
            let mut put = |part, name, line, text| {
                let items = items.clone();
                out.push(Piece {
                    id: PieceId { items, part },
                    name,
                    file,
                    line,
                    text,
                });
            };
            match item {
                Item::ModInline { program, .. } => walk(program, file, above, out),
                Item::Function(func) => {
                    let text = Cow::Borrowed(func.body.as_str());
                    put(Part::Whole, func.name.written(), func.span.line, text);
                }
                Item::RawRust { text, span, .. } => {
                    put(Part::Whole, "", span.line, Cow::Borrowed(text.as_str()));
                }
                Item::EffectTrait(decl) => {
                    let text = Cow::Borrowed(decl.raw_trait.as_str());
                    put(Part::Whole, decl.name.written(), decl.span.line, text);
                    for method in &decl.methods {
                        if let (true, Some(range)) = (method.declares, &method.body_range) {
                            let part = Part::Default(method.params_end);
                            let text = Cow::Borrowed(&decl.raw_trait[range.clone()]);
                            put(part, method.name.written(), method.span.line, text);
                        }
                    }
                }
                Item::ImplBlock(block) => {
                    for (nth, member) in block.raw_items.iter().enumerate() {
                        let text = Cow::Owned(in_impl(&member.text));
                        put(Part::Member(nth), "", member.span.line, text);
                    }
                    for (nth, method) in block.methods.iter().enumerate() {
                        let text = Cow::Borrowed(method.body.as_str());
                        put(
                            Part::Method(nth),
                            method.name.written(),
                            method.span.line,
                            text,
                        );
                    }
                }
                _ => {}
            }
            above.pop();
        }
    }
    let mut out = Vec::new();
    walk(program, None, &mut Vec::new(), &mut out);
    out
}

/// A piece for which no single Rust source is correct in every configuration.
#[derive(Debug, PartialEq, Eq)]
pub struct Conflict {
    pub name: String,
    pub file: Option<String>,
    pub line: usize,
}

/// Merges the edits of all configurations. Returns them, and the pieces whose edits conflict. A
/// configuration for which `is_doubtful` returns true may disagree: it is probably invalid.
/// `on_override` receives the index of each configuration whose edit differs from the chosen one.
pub fn merged(
    program: &Program,
    configurations: &[&BTreeMap<PieceId, PieceEdits>],
    is_doubtful: &dyn Fn(usize) -> bool,
    on_override: &mut dyn FnMut(usize),
) -> (Changes, Vec<Conflict>) {
    let mut changes = Changes::default();
    let mut conflicts = Vec::new();
    for piece in pieces(program) {
        let all: Vec<(usize, &PieceEdits)> = configurations
            .iter()
            .enumerate()
            .filter_map(|(at, one)| Some((at, one.get(&piece.id)?)))
            .collect();
        let mut edits = Edits::new();
        let mut has_conflict = false;
        for key in all.iter().flat_map(|(_, one)| one.edits.keys()) {
            if edits.contains_key(key) {
                continue;
            }
            let present = all
                .iter()
                .filter(|(_, one)| is_present(&piece.text, &one.text, key.0));
            let proposed: Vec<(usize, Option<&String>)> =
                present.map(|(at, one)| (*at, one.edits.get(key))).collect();
            let agree = proposed.windows(2).all(|two| two[0].1 == two[1].1);
            let mut trusted = proposed.iter().filter(|(at, _)| agree || !is_doubtful(*at));
            // If only doubtful configurations disagree, take the first edit among them.
            let first = trusted.next();
            let text =
                first.map_or_else(|| proposed.iter().find_map(|(_, text)| *text), |one| one.1);
            has_conflict |= trusted.any(|(_, other)| *other != text);
            for (at, _) in proposed.iter().filter(|(_, other)| *other != text) {
                on_override(*at);
            }
            if let Some(text) = text {
                edits.insert(*key, text.clone());
            }
        }
        if has_conflict {
            conflicts.push(Conflict {
                name: piece.name.to_string(),
                file: piece.file.map(str::to_string),
                line: piece.line,
            });
        }
        if !edits.is_empty() {
            changes.0.insert(piece.id, edits);
        }
    }
    (changes, conflicts)
}

/// Whether the code at byte `at` of a piece is present in a configuration. Whitespace counts as
/// part of the code before it.
fn is_present(original: &str, stripped: &str, at: usize) -> bool {
    let (original, stripped) = (original.as_bytes(), stripped.as_bytes());
    let last = at.min(original.len().saturating_sub(1));
    let is_code = |at: &usize| {
        original
            .get(*at)
            .is_some_and(|byte| !byte.is_ascii_whitespace())
    };
    let at = (0..=last).rev().find(is_code);
    at.is_none_or(|at| stripped.get(at) == original.get(at))
}
