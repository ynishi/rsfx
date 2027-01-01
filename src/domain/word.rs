//! A name in the program.
//!
//! `r#now` and `now` are the same name in Rust. A [`Word`] keeps what was written and is compared by
//! its [`key`](Word::key), so a rule cannot tell the two apart. There is no `Display`, `Deref` or
//! `Borrow<str>`: each use of a name says whether it needs the [`key`](Word::key), what was
//! [`written`](Word::written) or the [`stem`](Word::stem). The type system does not stop a
//! comparison of the text of a token, so make a `Word` of the token first.
//!
//! Token matching is not a comparison of names: `rustc` takes `r#x` and `x` for different tokens in
//! the matcher of a macro.

use std::cmp::Ordering;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

use serde::{Deserialize, Deserializer, Serialize, Serializer};

/// The keywords of Rust, with the reserved ones, but without `Self`.
pub const KEYWORDS: [&str; 51] = [
    "abstract", "as", "async", "await", "become", "box", "break", "const", "continue", "crate",
    "do", "dyn", "else", "enum", "extern", "false", "final", "fn", "for", "gen", "if", "impl",
    "in", "let", "loop", "macro", "match", "mod", "move", "mut", "override", "priv", "pub", "ref",
    "return", "self", "static", "struct", "super", "trait", "true", "try", "type", "typeof",
    "unsafe", "unsized", "use", "virtual", "where", "while", "yield",
];

/// A name: a variable, a type, a function, a label, a macro and so on.
#[derive(Clone, Default)]
pub struct Word {
    written: Arc<str>,
}

impl Word {
    /// The name that a token is.
    pub fn of(ident: &proc_macro2::Ident) -> Self {
        Self::from_source(&ident.to_string())
    }

    /// A name in text that `rsfx` read itself, or one that `rsfx` writes.
    pub fn from_source(text: &str) -> Self {
        Self {
            written: Arc::from(text),
        }
    }

    /// A name that a format string captures: `{type}` is the variable `r#type`.
    pub fn captured(text: &str) -> Self {
        match is_reserved(text) {
            true => Self::from_source(&format!("r#{text}")),
            false => Self::from_source(text),
        }
    }

    /// What is compared: the name without `r#`, except before a keyword.
    pub fn key(&self) -> &str {
        match self.written.strip_prefix("r#") {
            Some(rest) if !is_reserved(rest) => rest,
            _ => &self.written,
        }
    }

    /// The name as it is written, for the generated Rust and for messages.
    pub fn written(&self) -> &str {
        &self.written
    }

    /// The name without any `r#`, to build another identifier from it.
    pub fn stem(&self) -> &str {
        self.written.strip_prefix("r#").unwrap_or(&self.written)
    }
}

/// Whether a path is this one name, as `rustc` reads it: `#[r#cfg(..)]` is `cfg`, and
/// `r#None` is `None`.
pub fn is_name(path: &syn::Path, name: &str) -> bool {
    path.get_ident()
        .is_some_and(|ident| Word::of(ident) == name)
}

/// The segments of a path as they are written, joined by `::`.
pub fn joined(path: &[Word]) -> String {
    let written: Vec<&str> = path.iter().map(Word::written).collect();
    written.join("::")
}

/// The keys of the segments of a path, joined by `::`: how a module is identified.
pub fn path_key(path: &[Word]) -> String {
    let keys: Vec<&str> = path.iter().map(Word::key).collect();
    keys.join("::")
}

/// A text of tokens, or a message, as it is compared: with the key of each name in it.
pub fn text_key(text: &str) -> String {
    let is_word = |ch: char| ch.is_alphanumeric() || ch == '_';
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(at) = rest.find("r#") {
        let (before, raw) = rest.split_at(at);
        let end = raw[2..]
            .find(|ch| !is_word(ch))
            .map_or(raw.len(), |len| len + 2);
        out.push_str(before);
        // Not the start of a raw string, or the end of `br#`.
        let is_name = end > 2 && !out.ends_with(is_word);
        match is_name {
            true => out.push_str(Word::from_source(&raw[..end]).key()),
            false => out.push_str(&raw[..end]),
        }
        rest = &raw[end..];
    }
    out.push_str(rest);
    out
}

/// Whether a name of this text is a keyword, or `_`: with `r#` it is not the same token.
fn is_reserved(text: &str) -> bool {
    matches!(text, "Self" | "_") || KEYWORDS.contains(&text)
}

impl PartialEq for Word {
    fn eq(&self, other: &Self) -> bool {
        self.key() == other.key()
    }
}

impl Eq for Word {}

impl PartialOrd for Word {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Word {
    fn cmp(&self, other: &Self) -> Ordering {
        self.key().cmp(other.key())
    }
}

impl Hash for Word {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.key().hash(state);
    }
}

/// A literal in the code is written without `r#`.
impl PartialEq<str> for Word {
    fn eq(&self, other: &str) -> bool {
        self.key() == other
    }
}

impl PartialEq<&str> for Word {
    fn eq(&self, other: &&str) -> bool {
        self.key() == *other
    }
}

impl fmt::Debug for Word {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.written.fmt(f)
    }
}

impl Serialize for Word {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(&self.written)
    }
}

impl<'de> Deserialize<'de> for Word {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let written = String::deserialize(deserializer)?;
        Ok(Self::from_source(&written))
    }
}

#[cfg(test)]
mod tests {
    use std::collections::{BTreeSet, HashSet};

    use super::*;

    fn word(text: &str) -> Word {
        Word::from_source(text)
    }

    #[test]
    fn a_name_is_the_same_with_and_without_raw_prefix() {
        assert_eq!(word("r#a"), word("a"));
        assert_eq!(word("r#a").cmp(&word("a")), Ordering::Equal);
        assert_eq!(HashSet::from([word("r#a"), word("a")]).len(), 1);
        assert_eq!(BTreeSet::from([word("r#a"), word("a")]).len(), 1);
        assert!(word("r#a") == "a");
        assert_eq!(word("r#a").written(), "r#a");
    }

    #[test]
    fn a_text_has_the_key_of_each_name() {
        for (text, key) in [
            ("m :: r#a < 'r#b >", "m :: a < 'b >"),
            ("`r#type` and `r#x`", "`r#type` and `x`"),
            (r##"r#"a"# br#"b"# r#c"##, r##"r#"a"# br#"b"# c"##),
            ("r#a r#a_b r#", "a a_b r#"),
        ] {
            assert_eq!(text_key(text), key);
        }
    }

    #[test]
    fn a_keyword_keeps_its_raw_prefix() {
        for keyword in ["type", "self", "Self", "crate", "super", "gen", "_"] {
            let raw = word(&format!("r#{keyword}"));
            assert_ne!(raw, word(keyword), "{keyword}");
            assert_eq!(raw.key(), raw.written());
            assert_eq!(raw.stem(), keyword);
        }
        assert_eq!(Word::captured("type"), word("r#type"));
        assert_eq!(Word::captured("a"), word("a"));
    }
}
