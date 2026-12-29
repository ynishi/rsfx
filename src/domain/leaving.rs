//! How a macro leaves the code around it, judged by its name alone.

/// How a macro leaves the code around it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Leaves {
    /// It panics (`panic!`, `unreachable!`, `todo!`, `unimplemented!`).
    Panics,
    /// It gives back an error (`bail!`).
    ReturnsError,
    /// It gives back an error, or goes on (`ensure!`).
    MayReturnError,
    /// It goes on, as far as is known.
    GoesOn,
}

/// By the last name of its path.
pub fn leaves(mac: &syn::Macro) -> Leaves {
    let name = mac.path.segments.last().map(|last| last.ident.to_string());
    match name.as_deref() {
        Some("panic" | "unreachable" | "todo" | "unimplemented") => Leaves::Panics,
        Some("bail") => Leaves::ReturnsError,
        Some("ensure") => Leaves::MayReturnError,
        _ => Leaves::GoesOn,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_macro_leaves_as_the_last_name_of_its_path_says() {
        for (text, expected) in [
            ("panic!()", Leaves::Panics),
            ("unreachable!()", Leaves::Panics),
            ("todo!()", Leaves::Panics),
            ("unimplemented!()", Leaves::Panics),
            ("std::panic!()", Leaves::Panics),
            ("bail!(\"no\")", Leaves::ReturnsError),
            ("anyhow::bail!(\"no\")", Leaves::ReturnsError),
            ("ensure!(k, \"no\")", Leaves::MayReturnError),
            ("assert!(k)", Leaves::GoesOn),
            ("println!(\"no\")", Leaves::GoesOn),
            ("unknown!()", Leaves::GoesOn),
        ] {
            let mac: syn::Macro = syn::parse_str(text).unwrap();
            assert_eq!(leaves(&mac), expected, "{text}");
        }
    }
}
