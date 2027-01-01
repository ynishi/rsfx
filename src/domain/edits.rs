//! The edits that pass capabilities in the generated Rust. The walk of
//! [`flow`](crate::domain::flow) makes them in the text of an
//! [`ExpandedBody`](crate::domain::expanded_body::ExpandedBody), and here they become edits of the body
//! as it is written.
//!
//! ```text
//! walk --> TextEdits of each text: Spot --> new text
//!             |
//!             v  SourceMap: where the tokens are written, and their copies in all the texts
//!          every copy has the same edit     --> Edits
//!          the code is from rules           --> Unwritable: Why::InRules
//!          a copy has another edit, or none --> Unwritable: Why::CopiesDiffer
//! ```
//!
//! A macro may use an argument several times. The argument is written once, so an edit of it applies
//! to all of its copies.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::rc::Rc;

use crate::domain::call_code::OwnText;
use crate::domain::expanded_body::{CodeOfFn, SourceMap};
use crate::domain::flow::Edits;

/// The part of the text that an edit replaces.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Spot {
    /// Nothing: it inserts before the closing delimiter of a group.
    EndOf { open: usize, close: usize },
    /// Nothing: it inserts before the token at this position.
    Before(usize),
    /// Some tokens, from their start to their end.
    Tokens { start: usize, end: usize },
    /// From a token up to the start of another one.
    UpTo { start: usize, next: usize },
}

impl Spot {
    pub fn tokens(range: Range<usize>) -> Self {
        Self::Tokens {
            start: range.start,
            end: range.end,
        }
    }

    /// The position of its first token, which stands for it.
    fn first(self) -> usize {
        match self {
            Self::EndOf { open: at, .. }
            | Self::Before(at)
            | Self::Tokens { start: at, .. }
            | Self::UpTo { start: at, .. } => at,
        }
    }

    /// The range in the body (`None`: the body does not have it).
    fn written(self, map: &SourceMap) -> Option<Range<usize>> {
        match self {
            Self::EndOf { open, close } => {
                let (_, close) = map.written_delimiters(open, close)?;
                Some(close..close)
            }
            Self::Before(at) => {
                let start = map.written_start(at)?;
                Some(start..start)
            }
            Self::Tokens { start, end } => map.written_range(&(start..end)),
            Self::UpTo { start, next } => map.written_up_to(start, next),
        }
    }
}

/// What an edit is for, as the diagnostic says it if the edit cannot be written.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Purpose {
    /// It passes the capability for an effect to a callee.
    Pass { effect: String, callee: String },
    /// Another use of the capability.
    Use { effect: String },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Why {
    /// It is code from the rules of a macro.
    InRules,
    /// Another copy of the argument does not need the same edit.
    CopiesDiffer,
}

/// An edit that cannot be written.
#[derive(Debug, PartialEq, Eq)]
pub struct Unwritable {
    /// Its position in the text.
    pub at: usize,
    pub purpose: Purpose,
    pub why: Why,
}

#[derive(Debug)]
struct TextEdit {
    text: String,
    purpose: Option<Purpose>,
}

/// Edits of the text. One that is made again, as in the second traversal of a loop, replaces the
/// first.
#[derive(Debug, Default)]
pub struct TextEdits(BTreeMap<Spot, TextEdit>);

impl TextEdits {
    /// Without a `purpose`, nobody is told if the edit cannot be written: an error is reported for the
    /// code already.
    pub fn add(&mut self, spot: Spot, text: String, purpose: Option<Purpose>) {
        self.0.insert(spot, TextEdit { text, purpose });
    }

    pub fn contains(&self, spot: Spot) -> bool {
        self.0.contains_key(&spot)
    }
}

/// A text that was walked: a body, or the code of a call that stays there.
pub struct WalkedText {
    pub place: Rc<CodeOfFn>,
    pub edits: TextEdits,
    /// The arguments of the calls that are walked in a text of their own, and not here.
    left_out: Vec<Range<usize>>,
}

impl WalkedText {
    pub fn new(place: &Rc<CodeOfFn>) -> Self {
        Self {
            place: Rc::clone(place),
            edits: TextEdits::default(),
            left_out: Vec::new(),
        }
    }

    /// The arguments of this call are not walked here.
    pub fn leave_out(&mut self, call: &syn::Macro) {
        let args = call.delimiter.span();
        let args = args.open().byte_range().start..args.close().byte_range().end;
        if !self.left_out.contains(&args) {
            self.left_out.push(args);
        }
    }

    fn map(&self) -> &SourceMap {
        &self.place.code().map
    }

    /// The positions in the walked code of the token that starts at `written` in the body as written.
    pub fn copies_of(&self, written: usize) -> impl Iterator<Item = usize> {
        let copies = self.map().copies_of(written).into_owned().into_iter();
        copies.filter(|copy| !self.left_out.iter().any(|range| range.contains(copy)))
    }
}

/// The number of a text, and a position in it.
type InText = (usize, usize);

/// How often the code of a call has the token that starts at `written` in the body as written, with
/// the code of the calls that stay in it. `texts` are those of the call.
pub(crate) fn copies_in_texts(texts: &[OwnText], written: usize) -> usize {
    // A text comes after each one with a call of it, so its number is known before that one's.
    let mut known = vec![0usize; texts.len()];
    for (number, own) in texts.iter().enumerate().rev() {
        let code = own.code.code();
        let mut args = BTreeSet::new();
        let mut count = 0usize;
        for (bang, text) in &own.calls {
            if code.is_certain(*bang) {
                args.extend(code.args_of(*bang).iter().copied());
                count = count.saturating_add(known[*text]);
            }
        }
        let copies = code.map.copies_of(written);
        let copies = copies.iter().filter(|copy| !args.contains(copy)).count();
        known[number] = count.saturating_add(copies);
    }
    known.first().copied().unwrap_or_default()
}

/// The edits of the body as written, and those that cannot be written there, each with the number of
/// its text. Every copy of an argument that was walked has to have the same edit.
pub fn into_written(texts: &mut [WalkedText]) -> (Edits, Vec<(usize, Unwritable)>) {
    let mut unwritable = Vec::new();
    let mut refuse = |(text, at): InText, edit: TextEdit, why| {
        let one = edit.purpose.map(|purpose| Unwritable { at, purpose, why });
        unwritable.extend(one.map(|one| (text, one)));
    };
    let mut places: BTreeMap<(usize, usize), Vec<(InText, TextEdit)>> = BTreeMap::new();
    for (number, text) in texts.iter_mut().enumerate() {
        for (spot, edit) in std::mem::take(&mut text.edits).0 {
            let at = spot.first();
            match spot.written(text.map()) {
                Some(range) => {
                    let place = places.entry((range.start, range.end));
                    place.or_default().push(((number, at), edit));
                }
                None => refuse((number, at), edit, Why::InRules),
            }
        }
    }
    let mut written = Edits::new();
    for ((start, end), edits) in places {
        let edited: BTreeSet<InText> = edits.iter().map(|(at, _)| *at).collect();
        let mut edits = edits.into_iter();
        let Some(((text, at), edit)) = edits.next() else {
            continue;
        };
        // The token that stands for the edit.
        let token = texts[text].map().written_start(at);
        let is_everywhere = texts.iter().enumerate().all(|(text, one)| {
            let mut copies = token.into_iter().flat_map(|token| one.copies_of(token));
            copies.all(|copy| edited.contains(&(text, copy)))
        });
        if is_everywhere && edits.all(|(_, other)| other.text == edit.text) {
            written.insert((start, end, 0), edit.text);
        } else {
            refuse((text, at), edit, Why::CopiesDiffer);
        }
    }
    unwritable.sort_by_key(|(text, one)| (*text, one.at));
    (written, unwritable)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::expanded_body::TextKind;
    use crate::domain::macros::Configured;
    use crate::domain::parser::parse_program;
    use crate::domain::symbols::Symbols;

    fn is_used() -> Option<Purpose> {
        let effect = "Store".to_string();
        Some(Purpose::Use { effect })
    }

    /// The edits of `fn f() { <call> }` with the text of that body for each of `walks`, where each
    /// name `n` in the text of the numbers in the walk becomes the text beside it. In a walk without
    /// any, the call in the body is left out.
    fn written(rules: &str, call: &str, walks: &[&[(usize, &str)]]) -> (Vec<String>, Vec<Why>) {
        let body = format!("{{ {call} }}");
        let source = format!("macro_rules! m {{ {rules} }}\nfn f() {body}\n");
        let program = parse_program(&source).unwrap();
        let configured = Configured::of(&program, None);
        let symbols = Symbols::of(&configured);
        let (code, _) = symbols.code_of(&configured.expanded);
        let expanded = symbols.expanded_body(&code[0]).unwrap();
        let text = expanded.body.block.brace_token.span.join().source_text();
        let text = text.unwrap();
        let places: Vec<usize> = text.match_indices('n').map(|(at, _)| at).collect();
        let place = Rc::new(CodeOfFn::new(&code[0], expanded, TextKind::Body));
        let texts = walks.iter().map(|edited| {
            let mut text = WalkedText::new(&place);
            for (number, new) in *edited {
                let at = places[*number];
                let spot = Spot::tokens(at..at + 1);
                text.edits.add(spot, (*new).to_string(), is_used());
            }
            if edited.is_empty() {
                text.left_out.push(0..usize::MAX);
            }
            text
        });
        let (edits, unwritable) = into_written(&mut texts.collect::<Vec<_>>());
        let edits = edits
            .into_iter()
            .map(|((start, end, _), text)| format!("{}{text}{}", &body[..start], &body[end..]));
        let why = unwritable.iter().map(|(_, one)| one.why);
        (edits.collect(), why.collect())
    }

    #[test]
    fn an_edit_is_written_if_every_copy_has_it() {
        let twice = "($e:expr) => { ($e, $e) };";
        let both = &[(0, "x"), (1, "x")][..];
        let edited = vec!["{ m!(x) }".to_string()];
        assert_eq!(written(twice, "m!(n)", &[both]), (edited, vec![]));
        for edits in [&[(0, "x")][..], &[(1, "x")], &[(0, "x"), (1, "y")]] {
            let (edits, why) = written(twice, "m!(n)", &[edits]);
            assert_eq!((edits.len(), why), (0, vec![Why::CopiesDiffer]));
        }
        let in_rules = written("($e:expr) => { ($e, n) };", "m!(n)", &[&[(1, "x")]]);
        assert_eq!(in_rules, (vec![], vec![Why::InRules]));
        // Nothing of a macro is in the text.
        let plain = written("() => {};", "(n, n)", &[&[(1, "x")]]);
        assert_eq!(plain, (vec!["{ (n, x) }".to_string()], vec![]));
    }

    #[test]
    fn an_edit_is_written_if_every_text_has_it() {
        let once = |walks: &[&[(usize, &str)]]| written("() => {};", "(n, n)", walks);
        let edited = || vec!["{ (x, n) }".to_string()];
        assert_eq!(once(&[&[(0, "x")], &[(0, "x")]]), (edited(), vec![]));
        for other in [&[(0, "y")], &[(1, "x")]] {
            let (edits, why) = once(&[&[(0, "x")], other]);
            assert!(edits.is_empty(), "{edits:?}");
            assert!(why.iter().all(|why| *why == Why::CopiesDiffer) && !why.is_empty());
        }
        // What is walked somewhere else has its edits there.
        assert_eq!(once(&[&[(0, "x")], &[]]), (edited(), vec![]));
    }
}
