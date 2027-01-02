//! In [`flow`](super): the place, the line and the name at a position, the diagnostics, and the
//! edits of the text.

use super::{Line, LocalName, Walk};
use crate::domain::ast::{Diagnostic, Effect};
use crate::domain::call_code::CallCode;
use crate::domain::code::RsfxCode;
use crate::domain::edits::{Purpose, Spot, Unwritable, Why, copies_in_texts};
use crate::domain::expanded_body::{SourcePlace, TextKind};
use crate::domain::macros::Written;
use crate::domain::word::Word;
use proc_macro2::{Ident, Span};
use syn::spanned::Spanned;
use syn::{Expr, Pat};

impl<'a> Walk<'a> {
    pub(super) fn line(&self, span: Span) -> Line {
        self.line_at(span.byte_range().start)
    }

    /// The line of the token at this position of the text.
    pub(super) fn line_at(&self, at: usize) -> Line {
        Line::Of {
            text: self.text.number,
            at,
        }
    }

    /// The name at this token of the text.
    pub(super) fn name(&self, name: &Ident) -> LocalName {
        self.name_in(name.span(), Word::of(name))
    }

    /// A name that is in the token of this span, such as in a format string.
    pub(super) fn name_in(&self, token: Span, text: Word) -> LocalName {
        let written = self.text.code().map.written(token.byte_range().start);
        let written = written.unwrap_or_else(|| Written::at_call_site(0));
        LocalName {
            text,
            origin: written.origin,
            at: written.at,
        }
    }

    /// The name of an effect as this function writes it.
    pub(super) fn shown(&self, effect: &Effect) -> String {
        self.symbols.shown(effect, &self.open)
    }

    /// Reports an effect that the function uses but lacks, or has only immutably.
    pub(super) fn report_missing(
        &mut self,
        code: RsfxCode,
        effect: &Effect,
        message: String,
        line: Line,
    ) {
        let one = self.located(code, message, line);
        self.missing.push((one.0.clone(), effect.clone()));
        self.add(one);
    }

    pub(super) fn report(&mut self, code: RsfxCode, message: String, line: Line) {
        let one = self.located(code, message, line);
        self.add(one);
    }

    /// A diagnostic with its line, its macro and its place.
    pub(super) fn located(
        &self,
        code: RsfxCode,
        message: String,
        line: Line,
    ) -> (Diagnostic, (TextKind, SourcePlace)) {
        let location = match line {
            Line::Head => self.text.place.location_in_head(0),
            Line::Of { text, at } => self.texts[text].place.location(at),
        };
        let mut one = Diagnostic::new(code, message, location.line);
        // The macro that generates the whole function is added to all of its diagnostics later.
        if self.placed.expanded_from.is_none() {
            one.name_macro(location.macro_name.as_deref());
        }
        (one, location.place)
    }

    /// Adds a diagnostic, unless the same is known for its place: a macro may use an argument
    /// twice, and several calls lead to the same rules.
    pub(super) fn add(&mut self, one: (Diagnostic, (TextKind, SourcePlace))) {
        if !self.diagnostics.contains(&one) {
            self.diagnostics.push(one);
        }
    }

    /// Reports an edit that the generated Rust needs and rsfx cannot write.
    /// `text` is the number of its text.
    pub(super) fn report_unwritable(&mut self, text: usize, one: &Unwritable) {
        let does = match &one.purpose {
            Purpose::Pass { effect, callee } => {
                format!("passes the capability `{effect}` to `{callee}`")
            }
            Purpose::Use { effect } => format!("uses the capability `{effect}`"),
        };
        let why = match (one.why, &one.purpose) {
            (Why::InRules, Purpose::Pass { .. }) => {
                "in the code of a macro, where rsfx cannot write it; write the call outside of the macro"
            }
            (Why::InRules, Purpose::Use { .. }) => {
                "in the code of a macro, where rsfx cannot write it; write this code outside of the macro"
            }
            (Why::CopiesDiffer, _) => {
                "in an argument that a macro uses more than once, and not each use needs it; bind the value with `let` first"
            }
        };
        let message = format!("function `{}` {does} {why}", self.func.name.written());
        self.report(RsfxCode::E0107, message, Line::Of { text, at: one.at });
    }

    /// Makes an edit that passes `effect` to `callee` (`None`: that uses it in another way). If it
    /// cannot be written, that is reported, unless [`Self::require`] reports that the function lacks
    /// the effect. It does not for a handler that rsfx does not lower: that may use any effect, but
    /// has no capability to pass.
    pub(super) fn edit(&mut self, spot: Spot, text: String, effect: &Effect, callee: Option<&str>) {
        let is_checked = self.lowered || !self.unrestricted;
        let is_reported = is_checked && self.held(effect).is_none();
        let effect = self.shown(effect);
        let purpose = match callee {
            Some(callee) => Purpose::Pass {
                effect,
                callee: callee.to_string(),
            },
            None => Purpose::Use { effect },
        };
        let edits = &mut self.texts[self.text.number].edits;
        edits.add(spot, text, (!is_reported).then_some(purpose));
    }

    /// Whether the move of a value into patterns can be written: the keyword (`let`, `match`), the
    /// patterns and the value are in the body as written, and the keyword and the patterns are in the
    /// code once. The edits at the other places of the move have to be possible as well.
    pub(super) fn can_write_moves(&self, keyword: Span, pats: &[&Pat], value: &Expr) -> bool {
        let map = &self.text.code().map;
        let is_once = |at: Span| self.is_walked_once(at.byte_range().start);
        let is_written = |at: Span| map.written_range(&at.byte_range()).is_some();
        is_once(keyword)
            && is_written(value.span())
            && pats
                .iter()
                .all(|pat| is_written(pat.span()) && is_once(pat.span()))
    }

    /// Whether the code that is walked has the token at this position of the text only once, also in
    /// the code of the calls that stay.
    fn is_walked_once(&self, at: usize) -> bool {
        let Some(written) = self.text.code().map.written_start(at) else {
            return false;
        };
        let in_body = self.texts[0].copies_of(written).count();
        let calls = self.calls.iter().filter(|((text, _), _)| *text == 0);
        let of_calls = calls.map(|(_, call)| match &call.code {
            CallCode::Texts(texts) => copies_in_texts(texts, written),
            _ => 0,
        });
        in_body + of_calls.sum::<usize>() == 1
    }
}
