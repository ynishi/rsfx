//! Diagnostic codes: [`RsfxCode`] lists the codes of rsfx, and [`Code`] is the code of a
//! diagnostic, which is either one of those or a foreign code.
//!
//! ## Numbers
//!
//! An `E` code is reported as an error and a `W` code as a warning. The hundreds digit of an error
//! code groups the rules: `E00xx` parsing, `E01xx` effects, `E02xx` linear values and blocking,
//! `E03xx` grades and states, `E04xx` module and function rules; the warnings are `W04xx`. A new
//! code takes the next free number of its group. Add it to [`RsfxCode`] and to the diagnostics page
//! of the guide (`site/content/docs/diagnostics.md`).
//!
//! The numbers belong to rsfx. `rustc` uses some of them with another meaning (`E0106`), so the
//! text alone does not identify the origin of a code: [`Code`] does.

use std::fmt;

use crate::domain::ast::Severity;

/// Generates the enum, its `as_str` and, for tests, the list of all variants from one list.
macro_rules! rsfx_codes {
    ($($(#[$doc:meta])* $name:ident,)*) => {
        /// A diagnostic code of rsfx.
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        pub enum RsfxCode {
            $($(#[$doc])* $name,)*
        }

        impl RsfxCode {
            #[cfg(test)]
            const ALL: &'static [Self] = &[$(Self::$name),*];

            /// Returns the code as text.
            pub fn as_str(self) -> &'static str {
                match self {
                    $(Self::$name => stringify!($name),)*
                }
            }
        }
    };
}

rsfx_codes! {
    /// rsfx cannot parse this code, so it cannot check it.
    E0001,
    /// A function uses an effect that it does not declare.
    E0101,
    /// `STM` is declared together with an external I/O effect.
    E0102,
    /// A name does not resolve to an effect or alias, or is ambiguous; an alias has a modifier; or
    /// a `#[mock(..)]` cannot be parsed.
    E0103,
    /// An effect is needed as `mut`, but is declared without `mut`.
    E0104,
    /// rsfx cannot resolve which function is called, or no single generated Rust is valid for every
    /// `#[cfg(..)]` configuration.
    E0105,
    /// A `using` names no `#[effect]` trait or struct.
    E0106,
    /// Code that rsfx has to check is inside a macro call or an `include!`, where rsfx cannot check
    /// it.
    E0107,
    /// A `with |..|` closure is not passed directly to a function with effects.
    E0108,
    /// The `with` clause of a method does not match its trait.
    E0109,
    /// One capability would be borrowed twice at once, one of the borrows mutable.
    E0110,
    /// The type parameter of an effect cannot be resolved, or gets only some of the effects it
    /// needs.
    E0111,
    /// An `#[effect]` struct cannot be a capability: it has no port field, or has type parameters.
    E0112,
    /// An `ensures` or `covers` cannot be checked: a function returns a mutable reference, and is a
    /// method in a trait `impl`, or uses `old(..)` and destructures a parameter in its signature.
    E0113,
    /// Two different `#[effect]` declarations have the same name.
    E0114,
    /// No configuration of the `#[cfg(..)]` predicates was found that yields a program.
    E0115,
    /// A `#[linear]` value is not consumed.
    E0201,
    /// A `#[linear]` struct implements `Clone` or `Copy`.
    E0202,
    /// A `#[linear]` value is held across an `.await`.
    E0203,
    /// `async` code does blocking work.
    E0204,
    /// A `#[linear(ghost)]` struct is not zero-sized, or implements `Drop`.
    E0205,
    /// A `#[linear]` value is used again after a pattern destructured it.
    E0206,
    /// The number of uses of an effect does not match its grade.
    E0301,
    /// An indexed effect is not in the required state.
    E0302,
    /// A function declares an effect that the `#[allow_effects(..)]` of its module does not allow.
    E0401,
    /// A module is used that `#[deps(..)]` does not list.
    E0402,
    /// A public function under `#[require_contracts]` has no non-vacuous contract.
    E0403,
    /// A `#[no_alloc]` function allocates, calls a function that does, or declares `Alloc`.
    E0404,
    /// A type that a module `#[owns(..)]` is constructed outside of that module.
    E0405,
    /// The `#[owns(..)]` declarations form a cycle, or do not have exactly one root.
    E0406,
    /// A `#[no_contract]` cannot be parsed, or gives no reason.
    E0407,
    /// An error is silently discarded under `#[no_swallow]`.
    E0408,
    /// An `#[allow_swallow]` cannot be parsed, or gives no reason.
    E0409,
    /// A catch-all arm hides variants under `#[no_wildcard_match]`.
    E0410,
    /// An `#[allow_wildcard_match]` cannot be parsed, or gives no reason.
    E0411,
    /// A sealed field is used outside of its module.
    E0412,
    /// A `#[seal_fields(..)]` cannot be parsed, names no field or a field that another module
    /// seals, or is not on a `mod`.
    E0413,
    /// An `old(..)` is where there is no value from before the call.
    E0414,
    /// A `#[generator]` cannot be used.
    E0415,
    /// A contract is vacuous.
    W0401,
    /// A `#[no_contract]` is not needed.
    W0402,
    /// An `#[allow_swallow]` is not needed.
    W0403,
    /// An `#[allow_wildcard_match]` is not needed.
    W0404,
    /// A field has the same name as a sealed field, and the type it belongs to is unknown.
    W0405,
    /// Code is not part of the program in any configuration that was found.
    W0406,
    /// A `#[linear(ghost)]` struct can be constructed outside of its module, so it proves nothing.
    W0407,
    /// A call of a macro of the program is not expanded, so what it generates is not checked.
    W0408,
}

impl RsfxCode {
    /// Returns the default severity of this code: a `W` code is a warning, any other code is an
    /// error. An error that occurs only in some `#[cfg(..)]` configurations may be downgraded to a
    /// warning later (see [`judged`](crate::domain::judged)).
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
    /// A code of rsfx.
    Rsfx(RsfxCode),
    /// A foreign code: a code of rustc or Verus, or a placeholder where they give none. The same
    /// text may also be a code of rsfx with a different meaning.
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
    fn each_code_has_a_unique_text_and_only_w_codes_warn() {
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

    /// The guide page has one row for each code, in declaration order.
    #[test]
    fn the_guide_lists_each_code_once() {
        let page = include_str!("../../site/content/docs/diagnostics.md");
        let rows = page.lines().filter_map(|line| line.strip_prefix("| `"));
        let listed: Vec<&str> = rows.filter_map(|row| row.split('`').next()).collect();
        let all: Vec<&str> = RsfxCode::ALL.iter().map(|code| code.as_str()).collect();
        assert_eq!(listed, all);
    }

    #[test]
    fn a_foreign_code_differs_from_an_rsfx_code_with_the_same_text() {
        assert_ne!(Code::Other("E0106".into()), RsfxCode::E0106);
    }
}
