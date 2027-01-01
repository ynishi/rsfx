//! How a macro affects control flow, judged by its name alone.

use crate::domain::macro_args::{std_macro, takes_no_code};

/// How a macro affects the control flow around it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MacroExit {
    /// It panics (`panic!`, `unreachable!`, `todo!`, `unimplemented!`).
    Panics,
    /// It returns an error (`bail!`).
    ReturnsError,
    /// It returns an error, or continues (`ensure!`).
    MayReturnError,
    /// It continues, as far as is known.
    Continues,
}

/// Classifies `mac` by the last segment of its path.
pub fn macro_exit(mac: &syn::Macro) -> MacroExit {
    let name = mac.path.segments.last().map(|last| last.ident.to_string());
    match name.as_deref() {
        Some("panic" | "unreachable" | "todo" | "unimplemented") => MacroExit::Panics,
        Some("bail") => MacroExit::ReturnsError,
        Some("ensure") => MacroExit::MayReturnError,
        _ => MacroExit::Continues,
    }
}

/// Whether the macro of the standard library with the name of `mac` continues, if its arguments do.
/// `false`: it always panics, or the standard library has none of that name, or one that may do
/// anything (`include!`). Whether `mac` is that macro is for the caller to decide.
pub fn is_continuing_in_std(mac: &syn::Macro) -> bool {
    let name = mac.path.segments.last().map(|last| last.ident.to_string());
    let is_known = |name: &str| {
        std_macro(name).is_some() || takes_no_code(name) || OTHERS_IN_STD.contains(&name)
    };
    macro_exit(mac) == MacroExit::Continues && name.as_deref().is_some_and(is_known)
}

/// Whether the name of `mac` is that of a macro that logs: one of `log` or `tracing`, by its name
/// alone or with the name of the crate. It continues.
pub fn is_logging(mac: &syn::Macro) -> bool {
    let names = mac.path.segments.iter().map(|one| one.ident.to_string());
    let names: Vec<String> = names.collect();
    let names: Vec<&str> = names.iter().map(String::as_str).collect();
    matches!(
        names.as_slice(),
        ["trace" | "debug" | "info" | "warn" | "error"]
            | [
                "log" | "tracing",
                "trace" | "debug" | "info" | "warn" | "error"
            ]
    )
}

/// The macros of the standard library that continue and are not in the table of
/// [`macro_args`](crate::domain::macro_args).
const OTHERS_IN_STD: [&str; 12] = [
    "cfg",
    "column",
    "concat",
    "env",
    "file",
    "include_bytes",
    "include_str",
    "is_x86_feature_detected",
    "line",
    "module_path",
    "option_env",
    "thread_local",
];

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_macro_is_classified_by_the_last_segment_of_its_path() {
        for (text, expected) in [
            ("panic!()", MacroExit::Panics),
            ("unreachable!()", MacroExit::Panics),
            ("todo!()", MacroExit::Panics),
            ("unimplemented!()", MacroExit::Panics),
            ("std::panic!()", MacroExit::Panics),
            ("bail!(\"no\")", MacroExit::ReturnsError),
            ("anyhow::bail!(\"no\")", MacroExit::ReturnsError),
            ("ensure!(k, \"no\")", MacroExit::MayReturnError),
            ("assert!(k)", MacroExit::Continues),
            ("println!(\"no\")", MacroExit::Continues),
            ("unknown!()", MacroExit::Continues),
        ] {
            let mac: syn::Macro = syn::parse_str(text).unwrap();
            assert_eq!(macro_exit(&mac), expected, "{text}");
        }
    }

    #[test]
    fn a_macro_continues_for_certain_only_if_the_standard_library_has_it() {
        for (text, expected) in [
            ("println!(\"no\")", true),
            ("std::println!(\"no\")", true),
            ("assert!(k)", true),
            ("stringify!(k)", true),
            ("line!()", true),
            ("panic!()", false),
            ("ensure!(k)", false),
            ("include!(\"code.rs\")", false),
            ("warn!(\"no\")", false),
        ] {
            let mac: syn::Macro = syn::parse_str(text).unwrap();
            assert_eq!(is_continuing_in_std(&mac), expected, "{text}");
        }
    }
}
