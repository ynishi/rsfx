//! `#[cfg(..)]` predicates.
//!
//! An unparsable predicate is treated as absent. rustc rejects it wherever it compiles it.

use std::collections::BTreeSet;
use std::fmt;
use std::str::FromStr;

use proc_macro2::{Span, TokenStream, TokenTree};
use quote::ToTokens;
use syn::parse::{Parse, ParseStream, Parser};
use syn::spanned::Spanned;

/// A configuration option that a `#[cfg(..)]` predicate tests: `unix`, `feature = "a"`.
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

    /// Parses the option as written in a `#[cfg(..)]`.
    fn from_str(text: &str) -> syn::Result<Self> {
        match syn::parse_str(text)? {
            Pred::Is(atom) => Ok(atom),
            _ => Err(syn::Error::new(
                Span::call_site(),
                "expected a single configuration option, such as `unix` or `feature = \"a\"`",
            )),
        }
    }
}

/// The options that are set in one configuration. All other options are unset.
#[derive(Debug, Clone, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct CfgSet(BTreeSet<Atom>);

impl CfgSet {
    pub fn has(&self, atom: &Atom) -> bool {
        self.0.contains(atom)
    }

    pub fn iter(&self) -> impl Iterator<Item = &Atom> {
        self.0.iter()
    }
}

impl FromIterator<Atom> for CfgSet {
    fn from_iter<T: IntoIterator<Item = Atom>>(all: T) -> Self {
        Self(all.into_iter().collect())
    }
}

/// The configuration in which the `#[cfg(..)]`s of a macro expansion, and those in the arguments of a
/// macro call, are evaluated.
#[derive(Debug, Clone)]
pub struct KnownCfg {
    on: CfgSet,
    /// The options whose value `on` tells (`None`: every option).
    known: Option<BTreeSet<Atom>>,
}

impl KnownCfg {
    /// Every option that is not in `on` is unset.
    pub fn complete(on: CfgSet) -> Self {
        Self { on, known: None }
    }

    /// Of the options in `known`, those that are not in `on` are unset. The value of any other
    /// option is unknown.
    pub fn among(on: CfgSet, known: BTreeSet<Atom>) -> Self {
        Self {
            on,
            known: Some(known),
        }
    }

    /// The options that are set.
    pub fn on(&self) -> &CfgSet {
        &self.on
    }

    /// Whether the predicate is known to be false. Code whose predicate is unknown is kept, so that
    /// it is checked.
    pub fn excludes(&self, pred: &Pred) -> bool {
        let value = |atom: &Atom| match &self.known {
            Some(known) if !known.contains(atom) => None,
            _ => Some(self.on.has(atom)),
        };
        pred.eval(&value) == Some(false)
    }
}

/// A `#[cfg(..)]` predicate.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Pred {
    /// `all(..)`. The empty list is `true`.
    All(Vec<Pred>),
    /// `any(..)`. The empty list is `false`.
    Any(Vec<Pred>),
    Not(Box<Pred>),
    Is(Atom),
}

impl Pred {
    /// The conjunction of all the `#[cfg(..)]`s among some attributes.
    pub fn of(attrs: &[syn::Attribute]) -> Self {
        let cfgs = attrs.iter().filter(|attr| is_name(attr.path(), "cfg"));
        Self::All(cfgs.filter_map(|attr| attr.parse_args().ok()).collect())
    }

    /// Like `of`, for attributes given as text.
    pub fn of_text(attrs: &str) -> Self {
        match attrs.contains("cfg") {
            true => Self::of(&outer(attrs)),
            false => Self::All(Vec::new()),
        }
    }

    /// The conjunction of the two predicates.
    pub fn and(&self, other: &Self) -> Self {
        let parts = |one: &Self| match one {
            Self::All(all) => all.clone(),
            one => vec![one.clone()],
        };
        Self::All([parts(self), parts(other)].concat())
    }

    /// The conjunction of the operands of this conjunction that are not operands of `other`: what
    /// it requires where `other` already holds.
    pub fn beyond(&self, other: &Self) -> Self {
        let known = other.conjuncts();
        let rest = self.conjuncts().iter().filter(|one| !known.contains(one));
        Self::All(rest.cloned().collect())
    }

    fn conjuncts(&self) -> &[Self] {
        match self {
            Self::All(all) => all,
            one => std::slice::from_ref(one),
        }
    }

    /// The predicate as an attribute, or nothing if it is trivially true.
    pub fn attr_text(&self) -> String {
        match self.is_none() {
            true => String::new(),
            false => format!("#[cfg({self})] "),
        }
    }

    /// Whether the predicate is trivially true: it holds in every configuration.
    pub fn is_none(&self) -> bool {
        matches!(self, Self::All(all) if all.is_empty())
    }

    /// Whether the predicate is written as the constant `false`.
    pub fn is_never(&self) -> bool {
        matches!(self, Self::Any(all) if all.is_empty())
    }

    pub fn holds(&self, on: &CfgSet) -> bool {
        self.eval(&|atom| Some(on.has(atom))) == Some(true)
    }

    /// Whether the predicate requires `atom`: it may hold when `atom` is set and cannot hold when
    /// `atom` is unset, whatever the values of the other options.
    pub fn needs(&self, atom: &Atom) -> bool {
        let never = |known: &dyn Fn(&Atom) -> Option<bool>| self.eval(known) == Some(false);
        !never(&|_| None) && never(&|one| (one == atom).then_some(false))
    }

    /// Evaluates the predicate under a partial assignment. `None`: the result is unknown.
    fn eval(&self, is: &dyn Fn(&Atom) -> Option<bool>) -> Option<bool> {
        let list = |all: &[Self], ends: bool| {
            let mut all = all.iter().map(|one| one.eval(is));
            // One operand equal to `ends` decides the result, even if other operands are unknown.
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
            Self::Not(one) => one.eval(is).map(|one| !one),
            Self::Is(atom) => is(atom),
        }
    }

    /// Whether the predicate tests any option.
    pub fn has_atoms(&self) -> bool {
        let mut atoms = BTreeSet::new();
        self.atoms(&mut atoms);
        !atoms.is_empty()
    }

    /// Collects the options that the predicate tests.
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

/// Writes the predicate as in a `#[cfg(..)]`.
impl fmt::Display for Pred {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (word, all) = match self {
            Self::All(all) => ("all", all.as_slice()),
            Self::Any(all) => ("any", all.as_slice()),
            Self::Not(one) => ("not", std::slice::from_ref(&**one)),
            Self::Is(atom) => return write!(f, "{atom}"),
        };
        write!(f, "{word}(")?;
        for (at, one) in all.iter().enumerate() {
            let comma = if at > 0 { ", " } else { "" };
            write!(f, "{comma}{one}")?;
        }
        f.write_str(")")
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
                _ => Err(syn::Error::new(path.span(), "invalid `cfg` predicate")),
            };
        }
        let value = match input.parse::<Option<syn::Token![=]>>()? {
            Some(_) => Some(input.parse::<syn::LitStr>()?.value()),
            None => None,
        };
        Ok(Self::Is(Atom { key, value }))
    }
}

/// Parses the outer attributes in a text of attributes.
pub fn outer(attrs: &str) -> Vec<syn::Attribute> {
    // rustc reports attributes that cannot be parsed.
    syn::Attribute::parse_outer
        .parse_str(attrs)
        .unwrap_or_default()
}

/// The outer attributes of any syntax node.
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

/// The `#[cfg(..)]`s among some attributes, as text to put before an item on the same line. Code
/// generated for an item is then compiled exactly when the item is.
pub fn text_of(attrs: &[syn::Attribute]) -> String {
    let cfgs = attrs.iter().filter(|attr| is_name(attr.path(), "cfg"));
    cfgs.map(|attr| format!("{} ", attr.to_token_stream()))
        .collect()
}

/// Like `text_of`, for attributes given as text.
pub fn text_in(attrs: &str) -> String {
    text_of(&outer(attrs))
}
use crate::domain::word::is_name;

#[cfg(test)]
mod tests {
    use super::*;

    fn pred(text: &str) -> Pred {
        syn::parse_str(text).unwrap()
    }

    fn on(all: &[&str]) -> CfgSet {
        let atom = |one: &&str| match one.split_once('=') {
            Some((key, value)) => Atom::new(key, Some(value)),
            None => Atom::new(one, None),
        };
        all.iter().map(atom).collect()
    }

    #[test]
    fn a_predicate_evaluates_as_in_rustc() {
        let holds = |text: &str, all: &[&str]| pred(text).holds(&on(all));
        assert!(holds("unix", &["unix"]) && !holds("unix", &["windows"]));
        assert!(holds("feature = \"a\"", &["feature=a"]));
        assert!(!holds("feature = \"a\"", &["feature=b"]) && !holds("feature", &["feature=a"]));
        assert!(holds("not(any(unix, windows))", &[]));
        assert!(!holds("not(any(unix, windows))", &["windows"]));
        assert!(holds("all(unix, not(feature = \"a\"),)", &["unix"]));
        // The empty lists, and the boolean literals.
        assert!(holds("all()", &[]) && !holds("any()", &[]));
        assert!(holds("true", &[]) && !holds("false", &[]));
        assert!(syn::parse_str::<Pred>("not(unix, windows)").is_err());
        assert!(syn::parse_str::<Pred>("some(unix)").is_err());
    }

    #[test]
    fn a_predicate_is_written_as_it_is_parsed() {
        for text in [
            "unix",
            "feature = \"a\"",
            "all()",
            "any()",
            "not(all(unix, feature = \"a\"))",
            "any(not(unix), all(test, windows))",
        ] {
            assert_eq!(pred(text).to_string(), text);
        }
        assert_eq!(pred("all()").attr_text(), "");
        assert_eq!(pred("unix").attr_text(), "#[cfg(unix)] ");
    }

    #[test]
    fn code_is_excluded_only_by_a_predicate_that_is_known_to_be_false() {
        let known = |all: &[&str]| on(all).iter().cloned().collect();
        let among = KnownCfg::among(on(&["unix"]), known(&["unix", "windows"]));
        for (text, is_excluded) in [
            ("unix", false),
            ("windows", true),
            ("any()", true),
            // The value of `test` is unknown.
            ("test", false),
            ("not(test)", false),
            ("all(test, windows)", true),
            ("any(test, windows)", false),
        ] {
            assert_eq!(among.excludes(&pred(text)), is_excluded, "{text}");
        }
        let complete = KnownCfg::complete(on(&["unix"]));
        assert!(complete.excludes(&pred("test")) && !complete.excludes(&pred("not(test)")));
    }

    #[test]
    fn a_predicate_requires_only_what_the_enclosing_one_does_not() {
        let beyond = |one: &str, other: &str| pred(one).beyond(&pred(other));
        assert!(beyond("all(unix)", "all(unix, test)").is_none());
        assert_eq!(beyond("all(unix, test)", "all(unix)"), pred("all(test)"));
        assert_eq!(beyond("all(unix)", "all()"), pred("all(unix)"));
    }

    #[test]
    fn a_predicate_requires_the_options_it_cannot_hold_without() {
        let test = Atom::new("test", None);
        for (text, needs) in [
            ("test", true),
            ("all(test, unix)", true),
            ("all(unix, any(test))", true),
            ("not(not(test))", true),
            ("any(test, unix)", false),
            ("not(test)", false),
            // The predicate is never true.
            ("all(test, any())", false),
            ("unix", false),
        ] {
            assert_eq!(pred(text).needs(&test), needs, "{text}");
        }
    }
}
