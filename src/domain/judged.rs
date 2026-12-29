//! What is said of a program, and how it becomes Rust, over all the ways its `#[cfg(..)]`s go.
//!
//! ```text
//! text --+-- where `unix` ------- what is wrong -+- its changes --+--> what is said of the text
//!        +-- where `not(unix)` -- what is wrong -+- its changes --+--> one Rust for all of them
//! ```
//!
//! Each way is a program of its own, and is looked at as one. What is wrong in one of them is
//! wrong, and is said with where it is.
//!
//! A way that is likely to be no program (see [`Doubt`]) is looked at, too. What is wrong there
//! alone is a warning, which says what the doubt is: who means the way can mend it, and who does
//! not can say so with a `compile_error!`.
//!
//! What is said here, beside what the checks say:
//!
//! - [`E0105`](crate::domain::code::RsfxCode::E0105): name the module of what is called, or write
//!   the function once for each `#[cfg(..)]`.
//! - [`E0115`](crate::domain::code::RsfxCode::E0115): mend the name that is there twice, or the
//!   `compile_error!`.
//! - [`W0406`](crate::domain::code::RsfxCode::W0406): mend the `#[cfg(..)]` of the code, or take
//!   it out.

use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use serde::Serialize;

use crate::domain::ast::{About, Diagnostic, Program, Severity};
use crate::domain::cfg::On;
use crate::domain::cfg_doubt::{Anywhere, missing};
use crate::domain::cfg_strip::{Off, strip};
use crate::domain::cfg_ways::{Doubt, OneWay, Package, Part, Ways, Why, apart, ways};
use crate::domain::changes::{Changes, Place, Told, merged, told};
use crate::domain::code::RsfxCode;
use crate::domain::effect_check::{check_with, effects_declared_twice};
use crate::domain::symbols::Symbols;

/// So many ways are all looked at.
const MOST: usize = 64;

/// What is known of a program.
#[derive(Debug, Default)]
pub struct Judged {
    pub said: Vec<Diagnostic>,
    pub changes: Changes,
    pub looked: Looked,
}

/// How far a program was looked at, where that is not all there is to it.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
pub struct Looked {
    /// The ways that were looked at.
    pub ways: usize,
    /// Said where not every one was looked at.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub part: Option<Part>,
    /// The ways that were taken for no program.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub left_out: Vec<LeftOut>,
}

/// Ways that were taken for no program, and why.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct LeftOut {
    #[serde(rename = "where")]
    pub place: String,
    pub name: String,
    pub why: Why,
    pub file: Option<String>,
    pub line: usize,
}

impl Looked {
    /// What there is to say, a line for each.
    pub fn lines(&self) -> Vec<String> {
        let mut lines: Vec<String> = self.left_out.iter().map(ToString::to_string).collect();
        if let Some(part) = &self.part {
            let how = match part.every_three {
                true => ": every three of them together",
                false => ", and not every three of them together",
            };
            lines.push(format!("looked at {}{how}", self.how_many(part)));
        }
        lines
    }

    /// In how many ways, of how many.
    pub fn how_many(&self, part: &Part) -> String {
        let ways = self.ways;
        match part.of_at_most {
            Some(count) => format!("{ways} of at most {count} ways the `#[cfg(..)]`s can go"),
            None => format!("{ways} of more ways the `#[cfg(..)]`s can go than can be counted"),
        }
    }
}

impl fmt::Display for LeftOut {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let how = how(self.why);
        let at = at(self.file.as_deref(), self.line);
        write!(
            f,
            "{}: `{}` is {how} ({at}), so that this is taken for no program",
            self.place, self.name
        )
    }
}

fn how(why: Why) -> &'static str {
    match why {
        Why::Twice => "there twice",
        Why::Missing => "missing",
    }
}

fn at(file: Option<&str>, line: usize) -> String {
    match file {
        Some(file) => format!("{file}:{line}"),
        None => format!("line {line}"),
    }
}

/// What the doubt is, behind what is said of a way that is likely to be no program.
pub fn doubted(doubt: &Doubt, there: &str) -> String {
    format!(
        "; {there} `{}` is {} ({}), so that it is likely to be no program: say so with a `compile_error!`, or mend this",
        doubt.name,
        how(doubt.why),
        at(doubt.file.as_deref(), doubt.line),
    )
}

/// Tells whether a way lacks a name that others have.
pub struct Lacks<'a> {
    program: &'a Program,
    package: &'a Package,
    anywhere: OnceCell<Anywhere>,
}

impl<'a> Lacks<'a> {
    pub fn new(program: &'a Program, package: &'a Package) -> Self {
        Self {
            program,
            package,
            anywhere: OnceCell::new(),
        }
    }

    /// What is missing in `there`, which is the program in one of its ways.
    pub fn of(&self, there: &Program) -> Option<Doubt> {
        let anywhere = self.anywhere.get_or_init(|| Anywhere::of(self.program));
        missing(there, anywhere, self.package.crates.as_ref())
    }
}

/// One way of a program, as it was looked at.
pub struct Way {
    on: Vec<On>,
    program: Program,
    off: Off,
    said: Vec<Diagnostic>,
    told: BTreeMap<Place, Told>,
    doubt: OnceCell<Option<Doubt>>,
}

/// Looks at some ways, and gives what was seen of each, in their order.
pub type Each<'a> = &'a dyn Fn(Vec<Vec<On>>, &(dyn Fn(Vec<On>) -> Way + Sync)) -> Vec<Way>;

/// One after the other.
#[cfg(test)]
pub fn in_turn(all: Vec<Vec<On>>, look: &(dyn Fn(Vec<On>) -> Way + Sync)) -> Vec<Way> {
    all.into_iter().map(look).collect()
}

/// Every `#[cfg(..)]` says the same in all of `on`.
fn look(program: &Program, on: Vec<On>) -> Way {
    let first = on.first().cloned().unwrap_or_default();
    let (there, off) = strip(program, &first);
    let symbols = Symbols::of(&there);
    Way {
        said: check_with(&there, &symbols),
        told: told(program, &there, Some(&first), &symbols),
        doubt: OnceCell::new(),
        on,
        program: there,
        off,
    }
}

/// Look at every way of a program. Where two declarations stand for one effect, that is all that
/// is said: what would be said of effects that are mixed up is not to be trusted.
pub fn judge(program: &Program, package: &Package, each: Each<'_>) -> Judged {
    let as_written = |said: Option<Vec<Diagnostic>>| {
        let symbols = Symbols::of(program);
        Judged {
            said: said.unwrap_or_else(|| check_with(program, &symbols)),
            changes: Changes::of(program, &symbols),
            looked: Looked {
                ways: 1,
                ..Looked::default()
            },
        }
    };
    let twice = effects_declared_twice(program);
    if !twice.is_empty() {
        return as_written(Some(twice));
    }
    let Some(chosen) = ways(program, package, MOST) else {
        return as_written(None);
    };
    if chosen.all.is_empty() {
        return as_written(Some(vec![no_program(&chosen)]));
    }
    let left_out = chosen.twice.into_iter().filter_map(|one| {
        Some(LeftOut {
            place: one.place?,
            name: one.name,
            why: Why::Twice,
            file: one.file,
            line: one.line,
        })
    });
    let mut looked = Looked {
        ways: chosen.all.len(),
        part: chosen.part,
        left_out: left_out.collect(),
    };
    let all = chosen
        .all
        .into_iter()
        .map(|OneWay { on, doubt }| (on, doubt));
    let (all, doubts): (Vec<Vec<On>>, Vec<Option<Doubt>>) = all.unzip();
    let ways = each(all, &|on| look(program, on));
    for (way, doubt) in ways.iter().zip(doubts) {
        if doubt.is_some() {
            let _ = way.doubt.set(doubt);
        }
    }
    let joined = Joined {
        program,
        ways,
        lacks: Lacks::new(program, package),
        is_sure: looked.part.as_ref().is_none_or(|part| part.every_three),
    };
    let mut said = joined.said();
    let (changes, torn) = joined.changes(&mut looked);
    // What is wrong already may be why.
    if !said.iter().any(Diagnostic::is_error) {
        said.extend(torn);
    }
    Judged {
        said,
        changes,
        looked,
    }
}

/// What is said of a text that is no program anywhere, so that there is nothing to look at.
fn no_program(chosen: &Ways) -> Diagnostic {
    let twice = chosen.twice.first();
    let (file, line, why) = match (&chosen.refused, twice) {
        (_, Some(one)) => {
            let why = format!(" (`{}` is there twice)", one.name);
            (&one.file, one.line, why)
        }
        (Some((file, line)), None) => (file, *line, " (see this `compile_error!`)".to_string()),
        (None, None) => (&None, 1, String::new()),
    };
    let found = match chosen.part.as_ref().is_none_or(|part| part.every_three) {
        true => {
            "no target that rustc knows, and no choice of the other `#[cfg(..)]`s, gives a program"
        }
        false => "no way the `#[cfg(..)]`s can go was found that gives a program",
    };
    let message = format!("{found}{why}: nothing was looked at");
    Diagnostic::new(RsfxCode::E0115, message, line).in_file(file.as_deref())
}

/// The ways of a program that are put together.
struct Joined<'a> {
    program: &'a Program,
    ways: Vec<Way>,
    lacks: Lacks<'a>,
    /// Whether code that none of the ways has is known to be in none at all.
    is_sure: bool,
}

impl Joined<'_> {
    /// Why a way is likely to be no program.
    fn doubt(&self, way: &Way) -> Option<Doubt> {
        way.doubt
            .get_or_init(|| self.lacks.of(&way.program))
            .clone()
    }

    /// Where these ways are, of those.
    fn place(these: &[&Way], those: &[&Way]) -> Option<String> {
        let [these, those] =
            [these, those].map(|all| all.iter().flat_map(|way| &way.on).collect::<Vec<_>>());
        apart(&these, &those)
    }

    fn said(&self) -> Vec<Diagnostic> {
        let mut out: Vec<Diagnostic> = Vec::new();
        let mut seen: Vec<&Diagnostic> = Vec::new();
        for one in self.ways.iter().flat_map(|way| &way.said) {
            if !seen.contains(&one) {
                seen.push(one);
                out.extend(self.of_all(one));
            }
        }
        out.extend(self.never_there());
        out
    }

    /// What a diagnostic of some way says of the program.
    fn of_all(&self, one: &Diagnostic) -> Option<Diagnostic> {
        let there = self.ways.iter().filter(|way| !way.off.has(one));
        let (these, those): (Vec<&Way>, Vec<&Way>) = there.partition(|way| way.said.contains(one));
        let place = Self::place(&these, &those);
        let mut one = one.clone();
        match one.about {
            About::Need if place.is_some() => return None,
            About::Name if place.is_some() => one.severity = Severity::Warning,
            _ => {}
        }
        if let Some(place) = &place {
            one.message.push_str(&format!(" ({place})"));
        }
        if one.is_error() {
            let doubts: Option<Vec<Doubt>> = these.iter().map(|way| self.doubt(way)).collect();
            if let Some(doubt) = doubts.and_then(|all| all.into_iter().next()) {
                one.severity = Severity::Warning;
                let there = place.map_or("wherever this is,", |_| "there");
                one.message.push_str(&doubted(&doubt, there));
            }
        }
        Some(one)
    }

    /// The code that is in no way at all.
    fn never_there(&self) -> Vec<Diagnostic> {
        // What is in no way is not in the first.
        let first = self.ways.iter().take(1);
        let gone = first.flat_map(|way| way.off.iter());
        let never = gone.filter(|lines| {
            lines.asked.is_some() && self.ways.iter().all(|way| way.off.has_lines(lines))
        });
        let mut out: Vec<Diagnostic> = Vec::new();
        for lines in never {
            let message = match self.is_sure {
                true => {
                    "no target that rustc knows, and no choice of the other `#[cfg(..)]`s, gives a program with this code: it is not looked at"
                }
                false => {
                    "no way the `#[cfg(..)]`s can go was found that gives a program with this code: it is not looked at"
                }
            };
            let said = Diagnostic::new(RsfxCode::W0406, message, lines.first);
            let said = said.in_file(lines.file.as_deref());
            if !out.contains(&said) {
                out.push(said);
            }
        }
        out
    }

    fn changes(&self, looked: &mut Looked) -> (Changes, Vec<Diagnostic>) {
        let told: Vec<_> = self.ways.iter().map(|way| &way.told).collect();
        let mut yielded = BTreeSet::new();
        let (changes, torn) = merged(
            self.program,
            &told,
            &|at| self.doubt(&self.ways[at]).is_some(),
            &mut |at| {
                yielded.insert(at);
            },
        );
        // What Rust there is for these ways is not known to be right.
        let mut by_doubt: Vec<(Doubt, Vec<&Way>)> = Vec::new();
        for way in yielded.into_iter().map(|at| &self.ways[at]) {
            let Some(doubt) = self.doubt(way) else {
                continue;
            };
            match by_doubt.iter_mut().find(|(other, _)| *other == doubt) {
                Some((_, ways)) => ways.push(way),
                None => by_doubt.push((doubt, vec![way])),
            }
        }
        for (doubt, these) in by_doubt {
            let is_other = |way: &&Way| !these.iter().any(|one| std::ptr::eq(*one, *way));
            let those: Vec<&Way> = self.ways.iter().filter(is_other).collect();
            looked.left_out.push(LeftOut {
                place: Self::place(&these, &those).unwrap_or_default(),
                name: doubt.name,
                why: doubt.why,
                file: doubt.file,
                line: doubt.line,
            });
        }
        let torn = torn.into_iter().map(|one| {
            let what = match one.name.as_str() {
                "" => "this code".to_string(),
                name => format!("function `{name}`"),
            };
            let message = format!(
                "{what}: what a name in it stands for hangs on a `#[cfg(..)]`, and no one text in Rust fits every case; name its module, or write the function once for each"
            );
            Diagnostic::new(RsfxCode::E0105, message, one.line).in_file(one.file.as_deref())
        });
        (changes, torn.collect())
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

    fn judged(text: &str) -> (Program, Judged) {
        let program = parse_program(text).unwrap_or_else(|error| panic!("{error}\n{text}"));
        let judged = judge(&program, &Package::default(), &in_turn);
        (program, judged)
    }

    // ---- one text, and what it is in each way, with nothing of rsfx in between ----

    /// Some lines, or some that stand behind a `#[cfg(..)]` on a line before them.
    enum Node {
        Text(String),
        Where(&'static str, Vec<Node>),
    }

    fn text(line: impl Into<String>) -> Node {
        Node::Text(line.into())
    }

    /// The text: as it is written, or of what is there on one way with every line where it was.
    fn write(nodes: &[Node], on: Option<&On>, is_there: bool, out: &mut String) {
        for node in nodes {
            match node {
                Node::Text(text) if is_there => out.push_str(&format!("{text}\n")),
                Node::Text(text) => out.push_str(&"\n".repeat(text.matches('\n').count() + 1)),
                Node::Where(pred, nodes) => {
                    let holds = on.is_none_or(|on| holds(&syn::parse_str(pred).unwrap(), on));
                    match on {
                        None => out.push_str(&format!("#[cfg({pred})]\n")),
                        Some(_) => out.push('\n'),
                    }
                    write(nodes, on, is_there && holds, out);
                }
            }
        }
    }

    fn holds(pred: &syn::Meta, on: &On) -> bool {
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

    /// Takes out of some Rust what is not there on one way, as rustc does.
    struct Taker<'a>(&'a On);

    impl Taker<'_> {
        fn is_there(&self, attrs: &mut Vec<syn::Attribute>) -> bool {
            let mut is_there = true;
            attrs.retain(|attr| {
                let is_cfg = attr.path().is_ident("cfg");
                if is_cfg {
                    is_there &= holds(&attr.parse_args().unwrap(), self.0);
                }
                !is_cfg
            });
            is_there
        }

        fn has_item(&self, item: &mut syn::Item) -> bool {
            self.is_there(match item {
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
            self.is_there(match stmt {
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

    impl VisitMut for Taker<'_> {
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
                syn::ImplItem::Fn(method) => self.is_there(&mut method.attrs),
                _ => panic!("a member that none of the programs has"),
            });
            visit_mut::visit_item_impl_mut(self, item);
        }

        fn visit_block_mut(&mut self, block: &mut syn::Block) {
            block.stmts.retain_mut(|stmt| self.has_stmt(stmt));
            visit_mut::visit_block_mut(self, block);
        }

        fn visit_expr_match_mut(&mut self, expr: &mut syn::ExprMatch) {
            expr.arms.retain_mut(|arm| self.is_there(&mut arm.attrs));
            visit_mut::visit_expr_match_mut(self, expr);
        }
    }

    /// Rust as rustc has it on one way, without what is only written.
    fn taken(rust: &str, on: &On) -> String {
        let mut file = syn::parse_file(rust).unwrap_or_else(|error| panic!("{error}\n{rust}"));
        Taker(on).visit_file_mut(&mut file);
        quote::quote!(#file).to_string()
    }

    // ---- programs of which each way is one that rustc takes ----

    /// Of two predicates one holds, and never both.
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

        /// One of two that are never there together, each in its turn first.
        fn either(&mut self, one: Vec<Node>, other: Vec<Node>) -> [Node; 2] {
            let (a, b) = self.of(&PAIRS);
            let mut both = [Node::Where(a, one), Node::Where(b, other)];
            if self.roll(2) == 0 {
                both.reverse();
            }
            both
        }

        fn effects(&mut self) -> &'static str {
            // Mostly all that may be needed: what is wrong hides how the Rust is made.
            match self.roll(12) {
                0 => "",
                1 => " with { mut Log }",
                2 => " with { Clk, Console }",
                _ => " with { mut Log, Clk, Console }",
            }
        }
    }

    /// A function that says in many ways what another gives.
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

    /// Every way the predicates of these programs go: a target, a feature, and a test or none.
    fn every_way() -> Vec<On> {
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

    fn errors(judged: &Judged) -> BTreeSet<(usize, String)> {
        let errors = judged.said.iter().filter(|one| one.is_error());
        errors.map(|one| (one.line, one.code.to_string())).collect()
    }

    /// What came of one random program.
    #[derive(PartialEq)]
    enum Came {
        /// Rust that is right on every way.
        Made,
        /// What is wrong on some way.
        Wrong,
        /// There is no one text for its ways.
        Torn,
    }

    fn compared(seed: u64) -> Came {
        let nodes = program(&mut Dice(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15)));
        let mut whole = String::new();
        write(&nodes, None, true, &mut whole);
        let alone = every_way().into_iter().map(|on| {
            let mut text = String::new();
            write(&nodes, Some(&on), true, &mut text);
            let (program, judged) = judged(&text);
            (on, program, judged)
        });
        let alone: Vec<_> = alone.collect();
        let right: BTreeSet<_> = alone.iter().flat_map(|(_, _, one)| errors(one)).collect();

        let (program, judged) = judged(&whole);
        let mut said = errors(&judged);
        assert!(judged.looked.left_out.is_empty(), "seed {seed}:\n{whole}");
        if right.is_empty() && !said.is_empty() {
            said.retain(|(_, code)| *code != RsfxCode::E0105.as_str());
            assert!(said.is_empty(), "seed {seed}: {said:?}\n{whole}");
            return Came::Torn;
        }
        assert_eq!(said, right, "seed {seed}:\n{whole}");
        if !right.is_empty() {
            return Came::Wrong;
        }
        let rust = lower_to_rust(&program, &judged.changes).code;
        for (on, program, judged) in &alone {
            let own = lower_to_rust(program, &judged.changes).code;
            assert_eq!(
                taken(&rust, on),
                taken(&own, on),
                "seed {seed}, on {on:?}:\n{whole}\nbecomes\n{rust}"
            );
        }
        Came::Made
    }

    #[test]
    fn every_way_is_judged_and_made_as_if_it_were_all_there_is() {
        const PROGRAMS: u64 = 96;
        const THREADS: u64 = 8;
        let all: Vec<Came> = std::thread::scope(|scope| {
            let part = |first| (first..PROGRAMS).step_by(THREADS as usize).map(compared);
            let parts = (0..THREADS).map(|first| scope.spawn(move || part(first).collect()));
            let parts: Vec<std::thread::ScopedJoinHandle<'_, Vec<Came>>> = parts.collect();
            let parts = parts.into_iter().map(|part| part.join().unwrap());
            parts.flatten().collect()
        });
        let [made, wrong, torn] = [Came::Made, Came::Wrong, Came::Torn]
            .map(|came| all.iter().filter(|one| **one == came).count());
        assert!(
            made > 20 && wrong > 20 && torn > 5,
            "{made} made, {wrong} wrong, {torn} torn"
        );
    }
}
