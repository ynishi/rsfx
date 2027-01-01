//! The edits that pass capabilities in the generated Rust. The walk of
//! [`flow`](crate::domain::flow) makes them in the text of an
//! [`ExpandedBody`](crate::domain::expanded_body::ExpandedBody), and here they become edits of the body
//! as it is written.
//!
//! ```text
//! walk --> TextEdits: Spot --> new text
//!             |
//!             v  SourceMap: where the tokens are written, and their copies
//!          every copy has the same edit     --> Edits
//!          the code is from rules           --> Unwritable: Why::InRules
//!          a copy has another edit, or none --> Unwritable: Why::CopiesDiffer
//! ```
//!
//! A macro may use an argument several times. The argument is written once, so an edit of it applies
//! to all of its copies.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use crate::domain::expanded_body::SourceMap;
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

    /// The same edits of the body as written, and those that cannot be written there.
    pub fn into_written(self, map: &SourceMap) -> (Edits, Vec<Unwritable>) {
        let mut unwritable = Vec::new();
        let mut refuse = |at, edit: TextEdit, why| {
            unwritable.extend(edit.purpose.map(|purpose| Unwritable { at, purpose, why }));
        };
        let mut places: BTreeMap<(usize, usize), Vec<(usize, TextEdit)>> = BTreeMap::new();
        for (spot, edit) in self.0 {
            let at = spot.first();
            match spot.written(map) {
                Some(range) => {
                    let place = places.entry((range.start, range.end));
                    place.or_default().push((at, edit));
                }
                None => refuse(at, edit, Why::InRules),
            }
        }
        let mut written = Edits::new();
        for ((start, end), edits) in places {
            let edited: BTreeSet<usize> = edits.iter().map(|(at, _)| *at).collect();
            let mut edits = edits.into_iter();
            let Some((first, edit)) = edits.next() else {
                continue;
            };
            let is_everywhere = map.copies(first).iter().all(|copy| edited.contains(copy));
            if is_everywhere && edits.all(|(_, other)| other.text == edit.text) {
                written.insert((start, end, 0), edit.text);
            } else {
                refuse(first, edit, Why::CopiesDiffer);
            }
        }
        unwritable.sort_by_key(|one| one.at);
        (written, unwritable)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::macros::Configured;
    use crate::domain::parser::parse_program;
    use crate::domain::symbols::Symbols;

    /// The edits of `fn f() { <call> }`, where each name `n` in the text of the numbers in
    /// `edited` becomes the text beside it.
    fn written(rules: &str, call: &str, edited: &[(usize, &str)]) -> (Vec<String>, Vec<Why>) {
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
        let mut edits = TextEdits::default();
        for (number, new) in edited {
            let at = places[*number];
            let purpose = Purpose::Use {
                effect: "Store".to_string(),
            };
            edits.add(Spot::tokens(at..at + 1), (*new).to_string(), Some(purpose));
        }
        let (edits, unwritable) = edits.into_written(&expanded.map);
        let edits = edits
            .into_iter()
            .map(|((start, end, _), text)| format!("{}{text}{}", &body[..start], &body[end..]));
        let why = unwritable.iter().map(|one| one.why);
        (edits.collect(), why.collect())
    }

    #[test]
    fn an_edit_is_written_if_every_copy_has_it() {
        let twice = "($e:expr) => { ($e, $e) };";
        let both = [(0, "x"), (1, "x")];
        let edited = vec!["{ m!(x) }".to_string()];
        assert_eq!(written(twice, "m!(n)", &both), (edited, vec![]));
        for edits in [&[(0, "x")][..], &[(1, "x")], &[(0, "x"), (1, "y")]] {
            let (edits, why) = written(twice, "m!(n)", edits);
            assert_eq!((edits.len(), why), (0, vec![Why::CopiesDiffer]));
        }
        let in_rules = written("($e:expr) => { ($e, n) };", "m!(n)", &[(1, "x")]);
        assert_eq!(in_rules, (vec![], vec![Why::InRules]));
        // Nothing of a macro is in the text.
        let plain = written("() => {};", "(n, n)", &[(1, "x")]);
        assert_eq!(plain, (vec!["{ (n, x) }".to_string()], vec![]));
    }
}
