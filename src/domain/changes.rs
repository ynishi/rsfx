//! How the text of each piece of a program becomes Rust.
//!
//! One Rust stands for all the ways the `#[cfg(..)]`s of a program can go. So a change has to be
//! the same in every way that has its place, and what no one text can say is refused:
//!
//! ```text
//! #[cfg(unix)]       use port::run;      in this way    run()  ->  run(log)
//! #[cfg(not(unix))]  use quiet::run;     in the other   run()
//! ```
//!
//! What only one way has is changed as it says.

use std::borrow::Cow;
use std::collections::BTreeMap;

use crate::domain::ast::{Item, Program};
use crate::domain::cfg::On;
use crate::domain::cfg_strip::methods_on;
use crate::domain::flow::{Edits, analyze};
use crate::domain::symbols::{Placed, Symbols, submodule};

/// Which part of an item.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Part {
    /// All of it, but for the functions that rsfx reads.
    Whole,
    /// The body of an operation that has a `with`, by where its parameters end.
    Default(usize),
    /// A member of an `impl` that is no method, by its place among them.
    Member(usize),
    /// A method, by its place among them.
    Method(usize),
}

/// A piece of code: the place of each item on the way down to it, and which part of the last.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Place {
    items: Vec<usize>,
    part: Part,
}

/// The changes of every piece.
#[derive(Debug, Default)]
pub struct Changes(BTreeMap<Place, Edits>);

impl Changes {
    /// Of a program that is there as it is written.
    pub fn of(program: &Program, symbols: &Symbols) -> Self {
        let told = told(program, program, None, symbols).into_iter();
        Self(told.map(|(place, told)| (place, told.edits)).collect())
    }

    pub fn at(&self, items: &[usize], part: Part) -> Cow<'_, Edits> {
        let items = items.to_vec();
        self.0
            .get(&Place { items, part })
            .map_or_else(Cow::default, Cow::Borrowed)
    }
}

/// What one way says of a piece.
#[derive(Debug)]
pub struct Told {
    /// The text, with blanks for what is not there.
    text: String,
    edits: Edits,
}

/// What a way of a program says of each piece it has. `there` is `whole` in that way.
pub fn told(
    whole: &Program,
    there: &Program,
    on: Option<&On>,
    symbols: &Symbols,
) -> BTreeMap<Place, Told> {
    let mut teller = Teller {
        on,
        symbols,
        items: Vec::new(),
        told: BTreeMap::new(),
    };
    teller.program(whole, there, "");
    teller.told
}

struct Teller<'a> {
    on: Option<&'a On>,
    symbols: &'a Symbols,
    items: Vec<usize>,
    told: BTreeMap<Place, Told>,
}

impl Teller<'_> {
    fn program(&mut self, whole: &Program, there: &Program, module: &str) {
        for (at, (whole, there)) in whole.items.iter().zip(&there.items).enumerate() {
            self.items.push(at);
            self.item(whole, there, module);
            self.items.pop();
        }
    }

    fn put(&mut self, part: Part, text: &str, edits: Edits) {
        let items = self.items.clone();
        let text = text.to_string();
        self.told
            .insert(Place { items, part }, Told { text, edits });
    }

    /// The body of a function that rsfx reads.
    fn function(&mut self, part: Part, placed: Placed<'_>) {
        // A body that cannot be read was refused by the parser.
        let edits = analyze(&placed, self.symbols).map_or_else(
            |_| Edits::new(),
            |mut analysis| {
                analysis.edits.append(&mut analysis.moves);
                analysis.edits
            },
        );
        self.put(part, &placed.func.body, edits);
    }

    /// Rust that is passed on: where linear structs are taken apart in it.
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

    fn item(&mut self, whole: &Item, there: &Item, module: &str) {
        let symbols = self.symbols;
        match there {
            Item::ModInline { name, program, .. } => {
                if let Item::ModInline { program: whole, .. } = whole {
                    self.program(whole, program, &submodule(module, name));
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
                // The methods that are not there are not in the block, and still have their place.
                let methods: Vec<usize> = match (self.on, whole) {
                    (Some(on), Item::ImplBlock(whole)) => {
                        methods_on(whole, on).map(|(nth, _)| nth).collect()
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

/// What stands before a member of an `impl`, for it to be read as one.
pub const IN_IMPL: &str = "impl T {";

/// A member of an `impl` as it is read.
pub fn in_impl(member: &str) -> String {
    format!("{IN_IMPL}{member}}}")
}

/// A piece of a program that may be changed.
struct Piece<'a> {
    place: Place,
    /// What it is called where it is spoken of.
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
                    place: Place { items, part },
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
                    put(Part::Whole, func.name.as_str(), func.span.line, text);
                }
                Item::RawRust { text, span, .. } => {
                    put(Part::Whole, "", span.line, Cow::Borrowed(text.as_str()));
                }
                Item::EffectTrait(decl) => {
                    let text = Cow::Borrowed(decl.raw_trait.as_str());
                    put(Part::Whole, &decl.name, decl.span.line, text);
                    for method in &decl.methods {
                        if let (true, Some(range)) = (method.declares, &method.body_range) {
                            let part = Part::Default(method.params_end);
                            let text = Cow::Borrowed(&decl.raw_trait[range.clone()]);
                            put(part, &method.name, method.span.line, text);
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
                        put(Part::Method(nth), &method.name, method.span.line, text);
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

/// A piece that no one text can stand for in every way.
#[derive(Debug, PartialEq, Eq)]
pub struct Torn {
    pub name: String,
    pub file: Option<String>,
    pub line: usize,
}

/// The changes that are right in every way of a program, and the pieces that have none. A way that
/// `is_doubtful` may say something else: it is likely to be no program. `yields` is told which did.
pub fn merged(
    program: &Program,
    ways: &[&BTreeMap<Place, Told>],
    is_doubtful: &dyn Fn(usize) -> bool,
    yields: &mut dyn FnMut(usize),
) -> (Changes, Vec<Torn>) {
    let mut changes = Changes::default();
    let mut torn = Vec::new();
    for piece in pieces(program) {
        let all: Vec<(usize, &Told)> = ways
            .iter()
            .enumerate()
            .filter_map(|(at, way)| Some((at, way.get(&piece.place)?)))
            .collect();
        let mut edits = Edits::new();
        let mut is_torn = false;
        for key in all.iter().flat_map(|(_, told)| told.edits.keys()) {
            if edits.contains_key(key) {
                continue;
            }
            let there = all
                .iter()
                .filter(|(_, told)| is_there(&piece.text, &told.text, key.0));
            let said: Vec<(usize, Option<&String>)> =
                there.map(|(at, told)| (*at, told.edits.get(key))).collect();
            let is_one = said.windows(2).all(|two| two[0].1 == two[1].1);
            let mut firm = said.iter().filter(|(at, _)| is_one || !is_doubtful(*at));
            // Of doubtful ways alone, the first that says something.
            let first = firm.next();
            let text = first.map_or_else(|| said.iter().find_map(|(_, text)| *text), |one| one.1);
            is_torn |= firm.any(|(_, other)| *other != text);
            for (at, _) in said.iter().filter(|(_, other)| *other != text) {
                yields(*at);
            }
            if let Some(text) = text {
                edits.insert(*key, text.clone());
            }
        }
        if is_torn {
            torn.push(Torn {
                name: piece.name.to_string(),
                file: piece.file.map(str::to_string),
                line: piece.line,
            });
        }
        if !edits.is_empty() {
            changes.0.insert(piece.place, edits);
        }
    }
    (changes, torn)
}

/// Whether what stands at a byte of a piece is there in a way: what stands before a blank is what
/// the blank belongs to.
fn is_there(whole: &str, there: &str, at: usize) -> bool {
    let (whole, there) = (whole.as_bytes(), there.as_bytes());
    let last = at.min(whole.len().saturating_sub(1));
    let is_code = |at: &usize| {
        whole
            .get(*at)
            .is_some_and(|byte| !byte.is_ascii_whitespace())
    };
    let at = (0..=last).rev().find(is_code);
    at.is_none_or(|at| there.get(at) == whole.get(at))
}
