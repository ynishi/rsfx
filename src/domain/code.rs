//! The codes of diagnostics: [`RsfxCode`] for those of rsfx, and [`Code`] for what a diagnostic
//! carries, one of those or any other.
//!
//! ## Numbers
//!
//! An `E` is made as an error and a `W` as a warning. The hundreds of an error part the rules:
//! `E00xx` what cannot be read, `E01xx` effects, `E02xx` what is used up and what may block,
//! `E03xx` grades and states, `E04xx` the rules of a module or a function; the warnings are
//! `W04xx`. A new code takes the next free number of its group, and is added to [`RsfxCode`] and to
//! the page of the guide that has them all (`site/content/docs/diagnostics.md`).
//!
//! The numbers are those of rsfx. `rustc` has some of them with another meaning (`E0106`), so the
//! text alone does not say whose a code is: [`Code`] does.

use std::fmt;

use crate::domain::ast::Severity;

/// The enum, its texts and, for the tests, all of it, from one list.
macro_rules! rsfx_codes {
    ($($(#[$doc:meta])* $name:ident,)*) => {
        /// A code of rsfx.
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        pub enum RsfxCode {
            $($(#[$doc])* $name,)*
        }

        impl RsfxCode {
            #[cfg(test)]
            const ALL: &'static [Self] = &[$(Self::$name),*];

            /// The code as it is written.
            pub fn as_str(self) -> &'static str {
                match self {
                    $(Self::$name => stringify!($name),)*
                }
            }
        }
    };
}

rsfx_codes! {
    /// rsfx cannot read this code, so it cannot check it.
    E0001,
    /// An effect is used that the function does not declare.
    E0101,
    /// `STM` is declared together with an effect that reaches outside of the program.
    E0102,
    /// A name stands for no effect or alias, or for more than one, an alias has a mark, or a
    /// `#[mock(..)]` cannot be read.
    E0103,
    /// An effect is needed as `mut`, and is there without it.
    E0104,
    /// rsfx cannot tell which function is called, or no one text of Rust fits every `#[cfg(..)]`.
    E0105,
    /// A `using` names no `#[effect]` trait or struct.
    E0106,
    /// What rsfx follows is used in a macro or an `include!`, where it cannot.
    E0107,
    /// A `with |..|` closure is not given straight to a function with effects.
    E0108,
    /// The `with` of a method does not go with its trait.
    E0109,
    /// One capability would be lent twice, once of them as `mut`.
    E0110,
    /// A type parameter that stands for an effect cannot be made out, or is given too little.
    E0111,
    /// An `#[effect]` struct cannot be a capability: it holds no port, or has type parameters.
    E0112,
    /// An `ensures` or a `covers` cannot be held to: something is lent to be changed by the method of
    /// a trait, or by a function with an `old(..)` that takes an argument apart in its head.
    E0113,
    /// One name is declared as an effect in modules of two paths, or in those of one path and not
    /// the same each time.
    E0114,
    /// No way the `#[cfg(..)]`s can go was found that gives a program.
    E0115,
    /// A `#[linear]` value is not used up.
    E0201,
    /// A `#[linear]` struct has `Clone` or `Copy`.
    E0202,
    /// A `#[linear]` value is held across an `.await`.
    E0203,
    /// Blocking work is done in `async` code.
    E0204,
    /// A `#[linear(ghost)]` struct is something at run time.
    E0205,
    /// A `#[linear]` value is used again after a pattern took it apart.
    E0206,
    /// An effect is used more or less often than its grade says.
    E0301,
    /// An indexed effect is not in the state it has to be in.
    E0302,
    /// An effect is above the `#[allow_effects(..)]` of the module.
    E0401,
    /// A module that `#[deps(..)]` does not list is used.
    E0402,
    /// A public function under `#[require_contracts]` has no contract of substance.
    E0403,
    /// A `#[no_alloc]` function allocates, or declares `Alloc`.
    E0404,
    /// A type that a module `#[owns(..)]` is made outside of it.
    E0405,
    /// What the `#[owns(..)]`s say goes in a circle, or has not exactly one root.
    E0406,
    /// A `#[no_contract]` cannot be read, or gives no reason.
    E0407,
    /// An error is dropped without a word under `#[no_swallow]`.
    E0408,
    /// An `#[allow_swallow]` cannot be read, or gives no reason.
    E0409,
    /// A catch-all arm hides variants under `#[no_wildcard_match]`.
    E0410,
    /// An `#[allow_wildcard_match]` cannot be read, or gives no reason.
    E0411,
    /// A sealed field is used outside of its module.
    E0412,
    /// A `#[seal_fields(..)]` cannot be read, names no field or one that another module seals, or
    /// stands at no module.
    E0413,
    /// An `old(..)` stands where there is no value from before the call.
    E0414,
    /// A contract says nothing.
    W0401,
    /// A `#[no_contract]` is not needed.
    W0402,
    /// An `#[allow_swallow]` is not needed.
    W0403,
    /// An `#[allow_wildcard_match]` is not needed.
    W0404,
    /// A field has the name of a sealed one, and whose it is is not known.
    W0405,
    /// Code is in no program that was found.
    W0406,
    /// A `#[linear(ghost)]` struct can be made outside of its module, and so proves nothing.
    W0407,
}

impl RsfxCode {
    /// How grave a diagnostic with this code is when it is made: a `W` warns, any other is an
    /// error. What is wrong in some of the ways the `#[cfg(..)]`s can go alone may be turned down to
    /// a warning later (see [`judged`](crate::domain::judged)).
    pub fn severity(self) -> Severity {
        if self.as_str().starts_with('W') {
            Severity::Warning
        } else {
            Severity::Error
        }
    }
}

/// The code of a diagnostic.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Code {
    /// One of rsfx.
    Rsfx(RsfxCode),
    /// Any other: one that rustc or Verus gives, or what stands for one where they give none. The
    /// same text may be a code of rsfx, which means something else.
    Other(String),
}

impl fmt::Display for Code {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Rsfx(code) => code.as_str(),
            Self::Other(text) => text,
        })
    }
}

impl From<RsfxCode> for Code {
    fn from(code: RsfxCode) -> Self {
        Self::Rsfx(code)
    }
}

impl PartialEq<RsfxCode> for Code {
    fn eq(&self, other: &RsfxCode) -> bool {
        match self {
            Self::Rsfx(code) => code == other,
            Self::Other(_) => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::*;

    #[test]
    fn each_code_has_a_text_of_its_own_and_a_w_alone_warns() {
        let texts: BTreeSet<&str> = RsfxCode::ALL.iter().map(|code| code.as_str()).collect();
        assert_eq!(texts.len(), RsfxCode::ALL.len());
        for code in RsfxCode::ALL {
            let text = code.as_str();
            let (letter, number) = text.split_at(1);
            assert!(letter == "E" || letter == "W", "{text}");
            assert!(
                number.len() == 4 && number.bytes().all(|byte| byte.is_ascii_digit()),
                "{text}"
            );
            let warns = code.severity() == Severity::Warning;
            assert_eq!(warns, letter == "W", "{text}");
        }
    }

    /// The page of the guide has a row for each code, in the order they stand here.
    #[test]
    fn the_guide_has_each_code_once() {
        let page = include_str!("../../site/content/docs/diagnostics.md");
        let rows = page.lines().filter_map(|line| line.strip_prefix("| `"));
        let told: Vec<&str> = rows.filter_map(|row| row.split('`').next()).collect();
        let all: Vec<&str> = RsfxCode::ALL.iter().map(|code| code.as_str()).collect();
        assert_eq!(told, all);
    }

    #[test]
    fn a_code_of_another_is_not_one_of_rsfx_with_the_same_text() {
        assert_ne!(Code::Other("E0106".into()), RsfxCode::E0106);
    }
}
