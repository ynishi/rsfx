//! How a macro affects control flow, judged by its name alone.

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
}
