//! The `#[generator]` functions of a program: which of them `rsfx test` can use, and for which type.
//!
//! ```text
//! #[generator] fn --> Generators::of --+-- problems --> `E0415` (`effect_check`)
//!                                      +-- by type  --> how to construct a value (`own_types`)
//! ```
//!
//! A generator is a function of a module that constructs values of one struct or enum `T` of the
//! program. It returns `T`, `Option<T>` or `Result<T, E>`, also through a `use` or a `type`. Only
//! the source as written is read: rustc rejects the attribute in the expansion of a macro.
//!
//! # [`E0415`](crate::domain::code::RsfxCode::E0415)
//!
//! A generator is called with generated arguments and nothing else, and its type is constructed in
//! no other way. So it has no effects, is neither `async` nor `unsafe`, and is the only one for its
//! type; and neither the function nor the type has a type or a `const` parameter. The message names
//! the rule that the function violates. A lifetime parameter is allowed.
//!
//! `Result<T, impl Display>` is allowed, too. `R<impl Display>` with `type R<E> = Result<T, E>` is
//! not: `rsfx test` can then name `T` only through the return type, and Rust allows an
//! `impl Trait` nowhere but in the signature.

use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

use syn::visit::Visit;
use syn::visit_mut::{self, VisitMut};

use crate::domain::ast::{Attr, Diagnostic, FnDecl, Item, Program, is_generator_attr};
use crate::domain::cfg;
use crate::domain::code::RsfxCode;
use crate::domain::macros::Configured;
use crate::domain::own_types::display_type;
use crate::domain::symbols::{MAX_STEPS, Symbols, head_of, names_of, submodule};
use crate::domain::type_decls::{Key, TypeDecls};

/// How the return value of a generator contains the value of the type.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Output {
    Value,
    /// `Option<T>`
    Option,
    /// `Result<T, E>`
    Result,
}

/// How to name the type of the values in the module of the generator.
pub enum TypeName {
    /// As the signature writes it, with each omitted lifetime written as `'_`.
    Written(syn::Type),
    /// The signature does not write it, and the module may have no name for it: a `type` contains
    /// it. It is the `T` of this return type, an `Option<T>` or a `Result<T, E>`.
    Within(syn::Type),
}

/// A usable generator.
pub struct Generator {
    pub module: String,
    pub name: String,
    /// Its `#[cfg(..)]`s, as text to put before an item.
    pub cfg: String,
    pub sig: syn::Signature,
    pub type_name: TypeName,
    pub output: Output,
}

/// The generators of a program.
#[derive(Default)]
pub struct Generators {
    by_type: BTreeMap<Key, Generator>,
    problems: Vec<Diagnostic>,
}

impl Generators {
    pub fn of(configured: &Configured<'_>, decls: &TypeDecls, symbols: &Symbols) -> Self {
        let mut collector = Collector {
            types: Types { decls, symbols },
            found: Self::default(),
            locations: BTreeMap::new(),
        };
        collector.module(configured.written, "", None);
        collector.found
    }

    pub fn for_type(&self, key: &Key) -> Option<&Generator> {
        self.by_type.get(key)
    }

    /// Returns an [`E0415`](RsfxCode::E0415) for each generator that cannot be used.
    pub fn problems(self) -> Vec<Diagnostic> {
        self.problems
    }
}

/// Whether the item is marked `#[generator]`, or contains a function that is.
pub fn has_generator(item: &Item) -> bool {
    let is_marked = |func: &FnDecl| func.attrs.iter().any(Attr::is_generator);
    match item {
        Item::Function(func) => is_marked(func),
        Item::ImplBlock(block) => block.methods.iter().any(is_marked),
        Item::ModInline { program, .. } => program.items.iter().any(has_generator),
        Item::RawRust { text, .. } => !marked_members(text).is_empty(),
        Item::EffectTrait(decl) => !marked_members(&decl.raw_trait).is_empty(),
        _ => false,
    }
}

/// A marked method in raw Rust. The lines count from 1 in the text.
struct MarkedMember {
    name: String,
    line: usize,
    /// The line of a `#[generator]` with arguments.
    with_arguments: Option<usize>,
}

/// The marked methods of the `impl`s and the traits in raw Rust.
fn marked_members(text: &str) -> Vec<MarkedMember> {
    if !text.contains("generator") {
        return Vec::new();
    }
    let mut all = Vec::new();
    let mut add = |attrs: &[syn::Attribute], sig: &syn::Signature| {
        let marks = || attrs.iter().filter(|attr| is_generator_attr(attr));
        if marks().next().is_some() {
            let mut with_arguments = marks().filter(|attr| has_arguments(attr));
            all.push(MarkedMember {
                name: sig.ident.to_string(),
                line: sig.fn_token.span.start().line,
                with_arguments: with_arguments
                    .next()
                    .map(|attr| attr.pound_token.span.start().line),
            });
        }
    };
    // rustc reports text that does not parse.
    for item in syn::parse_file(text)
        .map(|file| file.items)
        .unwrap_or_default()
    {
        match item {
            syn::Item::Impl(block) => {
                for member in &block.items {
                    if let syn::ImplItem::Fn(func) = member {
                        add(&func.attrs, &func.sig);
                    }
                }
            }
            syn::Item::Trait(decl) => {
                for member in &decl.items {
                    if let syn::TraitItem::Fn(func) = member {
                        add(&func.attrs, &func.sig);
                    }
                }
            }
            _ => {}
        }
    }
    all
}

fn has_arguments(attr: &syn::Attribute) -> bool {
    !matches!(attr.meta, syn::Meta::Path(_))
}

/// The line of a `#[generator]` of the function with arguments, if it has one.
fn line_with_arguments(func: &FnDecl) -> Option<usize> {
    let marks = func.attrs.iter().filter(|attr| attr.is_generator());
    let mut wrong = marks.filter(|attr| cfg::outer(&attr.text).iter().any(has_arguments));
    wrong.next().map(|attr| attr.span.line)
}

const ARGUMENTS: &str = "`#[generator]` takes no arguments";
const METHOD: &str = "it is a method: write it as a function of a module";

struct Collector<'a> {
    types: Types<'a>,
    found: Generators,
    /// Where the generator of each type is, as used in a message.
    locations: BTreeMap<Key, String>,
}

impl Collector<'_> {
    fn module(&mut self, program: &Program, module: &str, parent_file: Option<&str>) {
        let file = program.file.as_deref().or(parent_file);
        for item in &program.items {
            match item {
                Item::Function(func) if has_generator(item) => self.function(func, module, file),
                Item::ImplBlock(block) => {
                    for func in &block.methods {
                        if func.attrs.iter().any(Attr::is_generator) {
                            let line = func.head_span.line;
                            self.method(&func.name, line, line_with_arguments(func), file);
                        }
                    }
                }
                Item::RawRust { text, span, .. } => self.members(text, span.line, file),
                Item::EffectTrait(decl) => self.members(&decl.raw_trait, decl.span.line, file),
                Item::ModInline { name, program, .. } => {
                    self.module(program, &submodule(module, name), file);
                }
                _ => {}
            }
        }
    }

    fn members(&mut self, text: &str, first_line: usize, file: Option<&str>) {
        let line = |line: usize| first_line + line - 1;
        for one in marked_members(text) {
            self.method(
                &one.name,
                line(one.line),
                one.with_arguments.map(line),
                file,
            );
        }
    }

    fn method(
        &mut self,
        name: &str,
        line: usize,
        with_arguments: Option<usize>,
        file: Option<&str>,
    ) {
        match with_arguments {
            Some(line) => self.report(name, ARGUMENTS, line, file),
            None => self.report(name, METHOD, line, file),
        }
    }

    fn function(&mut self, func: &FnDecl, module: &str, file: Option<&str>) {
        let line = func.head_span.line;
        if let Some(line) = line_with_arguments(func) {
            return self.report(&func.name, ARGUMENTS, line, file);
        }
        // rustc reports a head that does not parse.
        let Ok(head) = syn::parse_str::<syn::ItemFn>(&head_of(func)) else {
            return;
        };
        let made = self.types.unusable(func, &head.sig, module);
        let made = made.map_or_else(|| self.types.made_by(&head.sig, module), Err);
        let (key, output, type_name) = match made {
            Ok(made) => made,
            Err(why) => return self.report(&func.name, &why, line, file),
        };
        if let Some(first) = self.found.by_type.get(&key) {
            let why = format!(
                "`{}` already has the generator `{}` ({}), and a type can have only one",
                key.1, first.name, self.locations[&key]
            );
            return self.report(&func.name, &why, line, file);
        }
        let location = match file {
            Some(file) => format!("{file}:{line}"),
            None => format!("line {line}"),
        };
        self.locations.insert(key.clone(), location);
        let generator = Generator {
            module: module.to_string(),
            name: func.name.clone(),
            cfg: cfg::text_in(&func.attr_text()),
            sig: head.sig,
            type_name,
            output,
        };
        self.found.by_type.insert(key, generator);
    }

    fn report(&mut self, name: &str, why: &str, line: usize, file: Option<&str>) {
        let message = format!("generator `{name}` cannot be used: {why}");
        let diagnostic = Diagnostic::new(RsfxCode::E0415, message, line);
        self.found.problems.push(diagnostic.in_file(file));
    }
}

/// A type as written in a module.
#[derive(Clone)]
struct Scoped<'t> {
    ty: &'t syn::Type,
    module: String,
    /// The types that the parameters of the enclosing `type` stand for.
    args: Rc<HashMap<String, Scoped<'t>>>,
    /// The signature of the generator contains it, and not a `type`.
    in_signature: bool,
}

/// A type with every alias at its head resolved.
enum Head<'t> {
    /// A type of the program, and the same type as the signature writes it, if it does.
    Own(Key, Option<&'t syn::Type>),
    Option(Scoped<'t>),
    Result(Scoped<'t>),
    Other,
}

/// Resolves the types of the program.
struct Types<'a> {
    decls: &'a TypeDecls,
    symbols: &'a Symbols,
}

impl Types<'_> {
    /// Why the function cannot be called with generated arguments alone.
    fn unusable(&self, func: &FnDecl, sig: &syn::Signature, module: &str) -> Option<String> {
        if let Some(effect) = func.effects.iter().next() {
            let open = self.symbols.open_effects(func, module);
            let effect = self.symbols.shown(effect, &open);
            return Some(format!(
                "it has the effect `{effect}`, and a generator can have none"
            ));
        }
        if func.qualifiers.is_async {
            return Some("it is `async`".to_string());
        }
        if func.qualifiers.is_unsafe {
            return Some("it is `unsafe`".to_string());
        }
        let is_lifetime =
            |param: &syn::GenericParam| matches!(param, syn::GenericParam::Lifetime(_));
        // An `impl Trait` in an argument is a type parameter.
        let mut arguments = ImplTraits::default();
        sig.inputs
            .iter()
            .for_each(|input| arguments.visit_fn_arg(input));
        if !sig.generics.params.iter().all(is_lifetime) || arguments.found {
            return Some("it is generic".to_string());
        }
        None
    }

    /// Returns the type whose values the function returns, how it returns them, and how to name
    /// the type; `Err` with why it cannot be used.
    fn made_by(
        &self,
        sig: &syn::Signature,
        module: &str,
    ) -> Result<(Key, Output, TypeName), String> {
        let returned = match &sig.output {
            syn::ReturnType::Type(_, ty) => (**ty).clone(),
            syn::ReturnType::Default => syn::parse_quote!(()),
        };
        let whole = Scoped {
            ty: &returned,
            module: module.to_string(),
            args: Rc::default(),
            in_signature: true,
        };
        let (head, output) = match self.head(whole, None, 0) {
            Head::Option(value) => (self.head(value, None, 0), Output::Option),
            Head::Result(value) => (self.head(value, None, 0), Output::Result),
            head => (head, Output::Value),
        };
        let Head::Own(key, written) = head else {
            return Err(format!(
                "it returns `{}`, and not a struct or an enum of the program, or an `Option` or a `Result` of one",
                display_type(&returned)
            ));
        };
        let decl = &self.decls.types[&key];
        if decl.is_port {
            return Err(format!("`{}` holds capabilities", key.1));
        }
        let mut params = decl.generics.params.iter();
        if params.any(|param| !matches!(param, syn::GenericParam::Lifetime(_))) {
            return Err(format!("the type `{}` is generic", key.1));
        }
        if let Some(written) = written {
            let mut written = written.clone();
            WriteLifetimes {
                types: self,
                module,
            }
            .visit_type_mut(&mut written);
            return Ok((key, output, TypeName::Written(written)));
        }
        let mut returns = ImplTraits::default();
        returns.visit_type(&returned);
        if returns.found {
            return Err(format!(
                "it returns `{}`, an `impl Trait` in a `type` that contains `{}`: write the `Option` or the `Result` itself",
                display_type(&returned),
                key.1
            ));
        }
        Ok((key, output, TypeName::Within(returned)))
    }

    /// Resolves the type after `steps` other steps, up to [`MAX_STEPS`]. `written` is the same type
    /// as the signature writes it, if one of these steps found it there.
    fn head<'t>(
        &'t self,
        of: Scoped<'t>,
        written: Option<&'t syn::Type>,
        steps: usize,
    ) -> Head<'t> {
        let written = if of.in_signature {
            Some(of.ty)
        } else {
            written
        };
        let path = match of.ty {
            syn::Type::Paren(inner) => {
                return self.head(
                    Scoped {
                        ty: &inner.elem,
                        ..of
                    },
                    written,
                    steps,
                );
            }
            syn::Type::Group(inner) => {
                return self.head(
                    Scoped {
                        ty: &inner.elem,
                        ..of
                    },
                    written,
                    steps,
                );
            }
            syn::Type::Path(path) if path.qself.is_none() && steps <= MAX_STEPS => &path.path,
            _ => return Head::Other,
        };
        if let Some(name) = path.get_ident()
            && let Some(arg) = of.args.get(&name.to_string())
        {
            return self.head(arg.clone(), written, steps + 1);
        }
        let given: Vec<&syn::GenericArgument> = path
            .segments
            .last()
            .map(|last| arguments_of(last).filter(|arg| !is_lifetime_arg(arg)))
            .into_iter()
            .flatten()
            .collect();
        let scoped = |arg: &'t syn::GenericArgument| match arg {
            syn::GenericArgument::Type(ty) => Some(Scoped { ty, ..of.clone() }),
            _ => None,
        };
        let names = names_of(path);
        let found = self.symbols.expand_to_alias(&names, &of.module);
        for one in &found {
            let [name] = one.path.as_slice() else {
                continue;
            };
            let key = (one.module.clone(), name.clone());
            if self.decls.types.contains_key(&key) {
                return Head::Own(key, written);
            }
            let Some(alias) = self.decls.aliases.get(&key) else {
                continue;
            };
            let mut args: HashMap<String, Scoped<'t>> = HashMap::new();
            let params = alias.params.iter().filter(|name| !name.starts_with('\''));
            for (at, param) in params.enumerate() {
                let arg = match given.get(at) {
                    Some(arg) => scoped(arg),
                    // A default may refer to the parameters before it.
                    None => alias.defaults.get(param).map(|ty| Scoped {
                        ty,
                        module: key.0.clone(),
                        args: Rc::new(args.clone()),
                        in_signature: false,
                    }),
                };
                args.extend(arg.map(|arg| (param.clone(), arg)));
            }
            let target = Scoped {
                ty: &alias.ty,
                module: key.0,
                args: Rc::new(args),
                in_signature: false,
            };
            return self.head(target, written, steps + 1);
        }
        // A type of another crate is known by its name only: `anyhow::Result<T>` is a `Result`.
        let last = found.first().map_or(&names, |found| &found.path).last();
        let value = given.first().and_then(|arg| scoped(arg));
        match (last.map(String::as_str), value) {
            (Some("Option"), Some(value)) => Head::Option(value),
            (Some("Result"), Some(value)) => Head::Result(value),
            _ => Head::Other,
        }
    }

    /// The number of lifetime parameters of a type or an alias of the program.
    fn lifetimes_of(&self, path: &syn::Path, module: &str) -> usize {
        let found = self.symbols.expand_to_alias(&names_of(path), module);
        let of = found.iter().find_map(|one| {
            let [name] = one.path.as_slice() else {
                return None;
            };
            let key = (one.module.clone(), name.clone());
            let of_type = self.decls.types.get(&key);
            let of_alias = || {
                let params = &self.decls.aliases.get(&key)?.params;
                Some(params.iter().filter(|name| name.starts_with('\'')).count())
            };
            of_type
                .map(|decl| decl.generics.lifetimes().count())
                .or_else(of_alias)
        });
        of.unwrap_or(0)
    }
}

fn arguments_of(segment: &syn::PathSegment) -> impl Iterator<Item = &syn::GenericArgument> {
    let args = match &segment.arguments {
        syn::PathArguments::AngleBracketed(args) => Some(&args.args),
        _ => None,
    };
    args.into_iter().flatten()
}

fn is_lifetime_arg(arg: &syn::GenericArgument) -> bool {
    matches!(arg, syn::GenericArgument::Lifetime(_))
}

/// Finds an `impl Trait` in a type.
#[derive(Default)]
struct ImplTraits {
    found: bool,
}

impl<'ast> Visit<'ast> for ImplTraits {
    fn visit_type_impl_trait(&mut self, _: &'ast syn::TypeImplTrait) {
        self.found = true;
    }
}

/// Writes `'_` for each lifetime that a path to a type of the program omits: a return type may omit
/// them, and the header of an `impl` may not.
struct WriteLifetimes<'a> {
    types: &'a Types<'a>,
    module: &'a str,
}

impl VisitMut for WriteLifetimes<'_> {
    fn visit_type_path_mut(&mut self, path: &mut syn::TypePath) {
        visit_mut::visit_type_path_mut(self, path);
        let count = self.types.lifetimes_of(&path.path, self.module);
        let Some(last) = path.path.segments.last_mut() else {
            return;
        };
        if count == 0 || path.qself.is_some() || arguments_of(last).any(is_lifetime_arg) {
            return;
        }
        let omitted: syn::GenericArgument = syn::parse_quote!('_);
        let all = std::iter::repeat_n(&omitted, count).chain(arguments_of(last));
        last.arguments = syn::PathArguments::AngleBracketed(syn::parse_quote!(<#(#all),*>));
    }
}
