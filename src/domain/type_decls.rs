//! The declarations of the program's structs, enums, and type aliases, by module and name.
//!
//! [`TypeDecls::of`] reads the program of one configuration with its macro calls expanded. A type
//! or an alias in a `mod` that a macro expands to is collected, and its `has_place` tells it apart.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use quote::ToTokens;

use crate::domain::ast::{Item, Program};
use crate::domain::cfg::Pred;
use crate::domain::macros::Configured;
use crate::domain::symbols::submodule;

/// A type by its module and name.
pub type Key = (String, String);

/// The declaration of a type.
pub struct TypeDecl {
    pub attrs: Vec<syn::Attribute>,
    pub generics: syn::Generics,
    /// Its fields are all visible to other code.
    pub is_open: bool,
    /// The fields of the struct, or of each variant.
    pub shapes: Vec<(Option<String>, syn::Fields)>,
    pub is_public: bool,
    /// It holds capabilities.
    pub is_port: bool,
    /// Its module is written in the source, so that code can be appended to it.
    pub has_place: bool,
}

/// The declaration of a type alias.
pub struct Alias {
    /// The names of its generic parameters, in order.
    pub params: Vec<String>,
    /// The types that its parameters stand for where an argument is omitted, by parameter.
    pub defaults: HashMap<String, syn::Type>,
    pub ty: syn::Type,
    /// As in [`TypeDecl`].
    pub has_place: bool,
}

#[derive(Default)]
pub struct TypeDecls {
    pub types: BTreeMap<Key, TypeDecl>,
    /// The types with more than one definition: `types` holds the last one.
    pub duplicates: BTreeSet<Key>,
    /// An alias without parameters takes the place of one with them of the same name.
    pub aliases: HashMap<Key, Alias>,
}

impl TypeDecls {
    pub fn of(configured: &Configured<'_>) -> Self {
        let mut decls = Self::default();
        decls.module(&configured.expanded, Some(configured.written), "");
        decls
    }

    /// `written` is the module as written in the source, if it is.
    fn module(&mut self, program: &Program, written: Option<&Program>, module: &str) {
        let has_place = written.is_some();
        for item in &program.items {
            match item {
                Item::RawRust { text, .. } => self.raw(text, module, false, has_place),
                Item::LinearStruct(decl, _) => self.raw(&decl.raw_struct, module, false, has_place),
                Item::EffectStruct(decl) => self.raw(&decl.raw_struct, module, true, has_place),
                Item::ModInline { name, program, .. } => {
                    let written = written.and_then(|written| written_module(written, name));
                    self.module(program, written, &submodule(module, name));
                }
                _ => {}
            }
        }
    }

    fn raw(&mut self, text: &str, module: &str, is_port: bool, has_place: bool) {
        // rustc reports text that does not parse.
        for item in syn::parse_file(text)
            .map(|file| file.items)
            .unwrap_or_default()
        {
            let is_public =
                |visibility: &syn::Visibility| !matches!(visibility, syn::Visibility::Inherited);
            let (name, declared) = match item {
                syn::Item::Struct(decl) => {
                    let declared = TypeDecl {
                        is_open: decl.fields.iter().all(|field| is_public(&field.vis)),
                        attrs: decl.attrs,
                        generics: decl.generics,
                        shapes: vec![(None, decl.fields)],
                        is_public: is_public(&decl.vis),
                        is_port,
                        has_place,
                    };
                    (decl.ident, declared)
                }
                syn::Item::Enum(decl) => {
                    let kept = decl
                        .variants
                        .into_iter()
                        .filter(|variant| Pred::of(&variant.attrs).is_none());
                    let declared = TypeDecl {
                        attrs: decl.attrs,
                        generics: decl.generics,
                        is_open: true,
                        shapes: kept
                            .map(|variant| (Some(variant.ident.to_string()), variant.fields))
                            .collect(),
                        is_public: is_public(&decl.vis),
                        is_port,
                        has_place,
                    };
                    (decl.ident, declared)
                }
                syn::Item::Type(decl) => {
                    let key = (module.to_string(), decl.ident.to_string());
                    self.alias(key, decl, has_place);
                    continue;
                }
                _ => continue,
            };
            let key = (module.to_string(), name.to_string());
            if self.types.insert(key.clone(), declared).is_some() {
                self.duplicates.insert(key);
            }
        }
    }

    fn alias(&mut self, key: Key, decl: syn::ItemType, has_place: bool) {
        let defaults = decl.generics.type_params().filter_map(|param| {
            let default = param.default.clone()?;
            Some((param.ident.to_string(), default))
        });
        let defaults = defaults.collect();
        let params = decl.generics.params.iter().map(|param| match param {
            syn::GenericParam::Lifetime(param) => param.lifetime.to_token_stream().to_string(),
            syn::GenericParam::Type(param) => param.ident.to_string(),
            syn::GenericParam::Const(param) => param.ident.to_string(),
        });
        let alias = Alias {
            params: params.collect(),
            defaults,
            ty: *decl.ty,
            has_place,
        };
        if alias.params.is_empty() {
            self.aliases.insert(key, alias);
        } else {
            self.aliases.entry(key).or_insert(alias);
        }
    }
}

/// The submodule `name` of a module written in the source, if it is written there, too.
pub fn written_module<'a>(written: &'a Program, name: &str) -> Option<&'a Program> {
    written.items.iter().find_map(|item| match item {
        Item::ModInline {
            name: of, program, ..
        } if of == name => Some(program),
        _ => None,
    })
}
