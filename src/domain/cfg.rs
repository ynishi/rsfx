//! What a `#[cfg(..)]` asks for.
//!
//! One that cannot be read is taken to ask for nothing. rustc refuses it wherever it is compiled.

use std::collections::BTreeSet;
use std::fmt;
use std::str::FromStr;

use proc_macro2::{Span, TokenStream, TokenTree};
use quote::ToTokens;
use syn::parse::{Parse, ParseStream, Parser};
use syn::spanned::Spanned;

/// One thing a `#[cfg(..)]` may ask for: `unix`, `feature = "a"`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Atom {
    key: String,
    value: Option<String>,
}

impl Atom {
    pub fn new(key: &str, value: Option<&str>) -> Self {
        Self {
            key: key.to_string(),
            value: value.map(str::to_string),
        }
    }

    pub fn key(&self) -> &str {
        &self.key
    }

    pub fn value(&self) -> Option<&str> {
        self.value.as_deref()
    }
}

impl fmt::Display for Atom {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.value {
            Some(value) => write!(f, "{} = {value:?}", self.key),
            None => f.write_str(&self.key),
        }
    }
}

impl FromStr for Atom {
    type Err = syn::Error;

    /// As it is written in a `#[cfg(..)]`.
    fn from_str(text: &str) -> syn::Result<Self> {
        match syn::parse_str(text)? {
            Pred::Is(atom) => Ok(atom),
            _ => Err(syn::Error::new(
                Span::call_site(),
                "this is more than one predicate",
            )),
        }
    }
}

/// The predicates that hold somewhere. No other one does.
#[derive(Debug, Clone, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct On(BTreeSet<Atom>);

impl On {
    pub fn has(&self, atom: &Atom) -> bool {
        self.0.contains(atom)
    }

    pub fn iter(&self) -> impl Iterator<Item = &Atom> {
        self.0.iter()
    }
}

impl FromIterator<Atom> for On {
    fn from_iter<T: IntoIterator<Item = Atom>>(all: T) -> Self {
        Self(all.into_iter().collect())
    }
}

/// What a `#[cfg(..)]` says.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Pred {
    /// Also `true`, of nothing.
    All(Vec<Pred>),
    /// Also `false`, of nothing.
    Any(Vec<Pred>),
    Not(Box<Pred>),
    Is(Atom),
}

impl Pred {
    /// What stands behind all the `#[cfg(..)]`s among some attributes.
    pub fn of(attrs: &[syn::Attribute]) -> Self {
        let cfgs = attrs.iter().filter(|attr| attr.path().is_ident("cfg"));
        Self::All(cfgs.filter_map(|attr| attr.parse_args().ok()).collect())
    }

    /// The same of the text of some attributes.
    pub fn of_text(attrs: &str) -> Self {
        match attrs.contains("cfg") {
            true => Self::of(&outer(attrs)),
            false => Self::All(Vec::new()),
        }
    }

    /// Both this and that.
    pub fn and(&self, other: &Self) -> Self {
        let parts = |one: &Self| match one {
            Self::All(all) => all.clone(),
            one => vec![one.clone()],
        };
        Self::All([parts(self), parts(other)].concat())
    }

    /// Whether it asks for nothing: it holds everywhere.
    pub fn is_none(&self) -> bool {
        matches!(self, Self::All(all) if all.is_empty())
    }

    /// Whether it is written so that it never holds.
    pub fn is_never(&self) -> bool {
        matches!(self, Self::Any(all) if all.is_empty())
    }

    pub fn holds(&self, on: &On) -> bool {
        self.settled(&|atom| Some(on.has(atom))) == Some(true)
    }

    /// Whether it may hold where `atom` does, and cannot where `atom` does not, whatever the others
    /// say.
    pub fn needs(&self, atom: &Atom) -> bool {
        let never = |known: &dyn Fn(&Atom) -> Option<bool>| self.settled(known) == Some(false);
        !never(&|_| None) && never(&|one| (one == atom).then_some(false))
    }

    /// Whether it holds, as far as that is known of the predicates in it.
    fn settled(&self, is: &dyn Fn(&Atom) -> Option<bool>) -> Option<bool> {
        let list = |all: &[Self], ends: bool| {
            let mut all = all.iter().map(|one| one.settled(is));
            // One that is `ends` settles it, whether the others are known or not.
            let known = all.try_fold(Some(!ends), |whole, one| match one {
                Some(one) if one == ends => Err(()),
                None => Ok(None),
                Some(_) => Ok(whole),
            });
            known.unwrap_or(Some(ends))
        };
        match self {
            Self::All(all) => list(all, false),
            Self::Any(all) => list(all, true),
            Self::Not(one) => one.settled(is).map(|one| !one),
            Self::Is(atom) => is(atom),
        }
    }

    /// Whether there is a predicate in it.
    pub fn is_named(&self) -> bool {
        let mut atoms = BTreeSet::new();
        self.atoms(&mut atoms);
        !atoms.is_empty()
    }

    /// The predicates in it.
    pub fn atoms(&self, out: &mut BTreeSet<Atom>) {
        match self {
            Self::All(all) | Self::Any(all) => all.iter().for_each(|one| one.atoms(out)),
            Self::Not(one) => one.atoms(out),
            Self::Is(atom) => {
                out.insert(atom.clone());
            }
        }
    }
}

impl Parse for Pred {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        if let Some(is) = input.parse::<Option<syn::LitBool>>()? {
            return Ok(if is.value {
                Self::All(Vec::new())
            } else {
                Self::Any(Vec::new())
            });
        }
        let path = input.parse::<syn::Path>()?;
        let key = path.to_token_stream().to_string().replace(' ', "");
        if input.peek(syn::token::Paren) {
            let inner;
            syn::parenthesized!(inner in input);
            let all = inner.parse_terminated(Self::parse, syn::Token![,])?;
            let mut all: Vec<Self> = all.into_iter().collect();
            return match (key.as_str(), all.len()) {
                ("all", _) => Ok(Self::All(all)),
                ("any", _) => Ok(Self::Any(all)),
                ("not", 1) => Ok(Self::Not(Box::new(all.remove(0)))),
                _ => Err(syn::Error::new(path.span(), "this is no predicate")),
            };
        }
        let value = match input.parse::<Option<syn::Token![=]>>()? {
            Some(_) => Some(input.parse::<syn::LitStr>()?.value()),
            None => None,
        };
        Ok(Self::Is(Atom { key, value }))
    }
}

/// The attributes in a text of them.
pub fn outer(attrs: &str) -> Vec<syn::Attribute> {
    // What cannot be read is an error of rustc.
    syn::Attribute::parse_outer
        .parse_str(attrs)
        .unwrap_or_default()
}

/// The outer attributes of any piece of Rust.
pub fn attrs_of(node: &impl ToTokens) -> Vec<syn::Attribute> {
    let tokens = node.to_token_stream();
    let first = tokens.clone().into_iter().next();
    if !matches!(first, Some(TokenTree::Punct(mark)) if mark.as_char() == '#') {
        return Vec::new();
    }
    let read = |input: ParseStream<'_>| {
        let attrs = input.call(syn::Attribute::parse_outer)?;
        input.parse::<TokenStream>()?;
        Ok(attrs)
    };
    read.parse2(tokens).unwrap_or_default()
}

/// The `#[cfg(..)]`s among some attributes, as they stand before something on its line: what is
/// made for an item is there when the item is.
pub fn text_of(attrs: &[syn::Attribute]) -> String {
    let cfgs = attrs.iter().filter(|attr| attr.path().is_ident("cfg"));
    cfgs.map(|attr| format!("{} ", attr.to_token_stream()))
        .collect()
}

/// The same of the text of some attributes.
pub fn text_in(attrs: &str) -> String {
    text_of(&outer(attrs))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pred(text: &str) -> Pred {
        syn::parse_str(text).unwrap()
    }

    fn on(all: &[&str]) -> On {
        let atom = |one: &&str| match one.split_once('=') {
            Some((key, value)) => Atom::new(key, Some(value)),
            None => Atom::new(one, None),
        };
        all.iter().map(atom).collect()
    }

    #[test]
    fn a_predicate_holds_as_rustc_has_it() {
        let holds = |text: &str, all: &[&str]| pred(text).holds(&on(all));
        assert!(holds("unix", &["unix"]) && !holds("unix", &["windows"]));
        assert!(holds("feature = \"a\"", &["feature=a"]));
        assert!(!holds("feature = \"a\"", &["feature=b"]) && !holds("feature", &["feature=a"]));
        assert!(holds("not(any(unix, windows))", &[]));
        assert!(!holds("not(any(unix, windows))", &["windows"]));
        assert!(holds("all(unix, not(feature = \"a\"),)", &["unix"]));
        // Of nothing, and as a word.
        assert!(holds("all()", &[]) && !holds("any()", &[]));
        assert!(holds("true", &[]) && !holds("false", &[]));
        assert!(syn::parse_str::<Pred>("not(unix, windows)").is_err());
        assert!(syn::parse_str::<Pred>("some(unix)").is_err());
    }

    #[test]
    fn a_predicate_needs_what_it_cannot_hold_without() {
        let test = Atom::new("test", None);
        for (text, needs) in [
            ("test", true),
            ("all(test, unix)", true),
            ("all(unix, any(test))", true),
            ("not(not(test))", true),
            ("any(test, unix)", false),
            ("not(test)", false),
            // It never holds.
            ("all(test, any())", false),
            ("unix", false),
        ] {
            assert_eq!(pred(text).needs(&test), needs, "{text}");
        }
    }
}
