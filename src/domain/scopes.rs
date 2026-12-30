//! What a name means inside a body. Each block is a scope of its items and `use`s, as rustc has
//! it: they hold in the whole block, hide those of the blocks around it and of the module, and are
//! unknown outside of it. A `mod` in a body is a scope as well, and sees none of the blocks around
//! it.
//!
//! ```text
//! path --> Scopes::resolve(path, namespace)
//!            from the innermost scope outwards, up to a `mod` of the body
//!              1. an item                        --> Resolved::Local
//!              2. a `use`, or a `type` alias     --> rewrite the path, look it up from there
//!              3. a `use ..::*` that imports it  --> done
//!          nothing of the body has the name      --> Resolved::Outside
//! ```
//!
//! Values (`fn`, `static`, `const`, the constructor of a unit or tuple struct) and types (types,
//! traits, `mod`s) are two namespaces. Of two items of one name in one namespace, of which
//! `#[cfg(..)]` removes one, the one that asks for an effect is kept. A `use` is not followed again
//! while it is being followed, so every lookup ends.

use std::collections::hash_map::Entry;
use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

use syn::{Item, Stmt};

use crate::domain::symbols::{
    Found, Imports, Symbols, Ty, bare, foreign_item, names_of, static_type, thread_locals,
};

/// How many `use ..::*` are looked through one another: nesting every glob of a block in every
/// other would take time that grows with each of them.
const MAX_GLOBS: usize = 3;

/// The namespace in which the last segment of a path is looked up. The segments before it name
/// types and modules.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Namespace {
    Value,
    Type,
}

/// An item that a block, or a `mod` in a body, declares.
#[derive(Debug, Clone)]
pub enum LocalItem {
    /// A function, with the return type it is written with. Its code is checked with that of the
    /// function around it, so a call of it asks for nothing.
    Function(Option<Ty>),
    /// A function of an `extern` block.
    Foreign,
    /// A `static`, of an `extern` block or not.
    Static {
        is_state: bool,
    },
    Const,
    Module(Rc<BlockScope>),
    /// A type or a trait, or the constructor of a unit or tuple struct. Also what a path finds
    /// behind a name of the body that is no `mod`, as in `Type::name`.
    Type,
}

impl LocalItem {
    fn asks(&self) -> u8 {
        match self {
            Self::Foreign => 3,
            Self::Static { is_state: true } => 2,
            // What it declares may ask for an effect.
            Self::Module(_) => 1,
            _ => 0,
        }
    }

    /// Takes in another declaration of the same name, of which `#[cfg(..)]` removes one of the two.
    fn join(&mut self, other: Self) {
        match (self, other) {
            (Self::Module(one), Self::Module(two)) => {
                Rc::make_mut(one).merge(Rc::unwrap_or_clone(two));
            }
            (held, other) if other.asks() > held.asks() => *held = other,
            _ => {}
        }
    }
}

/// What a path names at a place in a body.
pub enum Resolved {
    Local(LocalItem),
    /// Not an item of the body: what the path may name outside of it.
    Outside(Vec<Found>),
}

impl Resolved {
    /// The candidates outside of the body, and the item of the body: one of the two is empty.
    pub fn parts(self) -> (Vec<Found>, Option<LocalItem>) {
        match self {
            Self::Local(item) => (Vec::new(), Some(item)),
            Self::Outside(found) => (found, None),
        }
    }
}

#[derive(Debug, Clone)]
struct Declared {
    item: LocalItem,
    /// Whether it is not private to its `mod`: a `use ..::*` from outside imports it.
    is_public: bool,
}

/// The items and `use`s of one block, or of one `mod` in a body.
#[derive(Debug, Clone, Default)]
pub struct BlockScope {
    values: HashMap<String, Declared>,
    types: HashMap<String, Declared>,
    uses: Imports,
    /// Those of [`Self::uses`] that are not private to the `mod`.
    public_uses: Imports,
    /// `type Name = path;`, which stands for that path where a type is named, each with whether it
    /// is not private.
    aliases: HashMap<String, (Vec<String>, bool)>,
    is_module: bool,
}

impl BlockScope {
    fn of_block(block: &syn::Block, symbols: &Symbols, module: &str) -> Self {
        let mut scope = Self::default();
        for stmt in &block.stmts {
            match stmt {
                Stmt::Item(item) => scope.add(item, symbols, module),
                Stmt::Macro(stmt) => scope.add_thread_locals(&stmt.mac, symbols, module),
                _ => {}
            }
        }
        scope
    }

    fn of_module(items: &[Item], symbols: &Symbols, module: &str) -> Self {
        let mut scope = Self {
            is_module: true,
            ..Self::default()
        };
        for item in items {
            scope.add(item, symbols, module);
        }
        scope
    }

    /// Records what an item declares. `module`: that of the function, from which the type of a
    /// `static` is read.
    fn add(&mut self, item: &Item, symbols: &Symbols, module: &str) {
        match item {
            Item::Fn(item) => {
                // The type parameters of the function mean nothing at a call of it.
                let is_generic = item.sig.generics.type_params().next().is_some();
                let ret = match &item.sig.output {
                    syn::ReturnType::Type(_, ty) if !is_generic => Some(Ty::full(ty)),
                    _ => None,
                };
                let function = LocalItem::Function(ret);
                declare(&mut self.values, &item.sig.ident, function, &item.vis);
            }
            Item::Static(item) => self.add_static(item, symbols, module),
            Item::Const(item) => {
                declare(&mut self.values, &item.ident, LocalItem::Const, &item.vis);
            }
            Item::Struct(item) => {
                declare(&mut self.types, &item.ident, LocalItem::Type, &item.vis);
                // `struct Name;` and `struct Name(..);` are values as well.
                if !matches!(item.fields, syn::Fields::Named(_)) {
                    declare(&mut self.values, &item.ident, LocalItem::Type, &item.vis);
                }
            }
            Item::Enum(item) => {
                declare(&mut self.types, &item.ident, LocalItem::Type, &item.vis);
            }
            Item::Union(item) => {
                declare(&mut self.types, &item.ident, LocalItem::Type, &item.vis);
            }
            Item::Trait(item) => {
                declare(&mut self.types, &item.ident, LocalItem::Type, &item.vis);
            }
            Item::TraitAlias(item) => {
                declare(&mut self.types, &item.ident, LocalItem::Type, &item.vis);
            }
            Item::Type(item) => self.add_alias(item),
            Item::Mod(item) => {
                let inside = item.content.as_ref().map(|(_, items)| {
                    LocalItem::Module(Rc::new(Self::of_module(items, symbols, module)))
                });
                let inside = inside.unwrap_or(LocalItem::Type);
                declare(&mut self.types, &item.ident, inside, &item.vis);
            }
            Item::ForeignMod(block) => {
                for item in &block.items {
                    match &*foreign_item(item) {
                        syn::ForeignItem::Fn(item) => {
                            let name = &item.sig.ident;
                            declare(&mut self.values, name, LocalItem::Foreign, &item.vis);
                        }
                        syn::ForeignItem::Static(item) => {
                            let state = LocalItem::Static { is_state: true };
                            declare(&mut self.values, &item.ident, state, &item.vis);
                        }
                        syn::ForeignItem::Type(item) => {
                            declare(&mut self.types, &item.ident, LocalItem::Type, &item.vis);
                        }
                        _ => {}
                    }
                }
            }
            Item::Use(item) => {
                self.uses.add(&item.tree, &mut Vec::new());
                if is_public(&item.vis) {
                    self.public_uses.add(&item.tree, &mut Vec::new());
                }
            }
            Item::Macro(item) => self.add_thread_locals(&item.mac, symbols, module),
            _ => {}
        }
    }

    fn add_static(&mut self, item: &syn::ItemStatic, symbols: &Symbols, module: &str) {
        let is_state = symbols.is_state(static_type(item), module);
        let declared = LocalItem::Static { is_state };
        declare(&mut self.values, &item.ident, declared, &item.vis);
    }

    fn add_thread_locals(&mut self, mac: &syn::Macro, symbols: &Symbols, module: &str) {
        for item in thread_locals(mac) {
            self.add_static(&item, symbols, module);
        }
    }

    fn add_alias(&mut self, item: &syn::ItemType) {
        let target = match &*item.ty {
            syn::Type::Path(ty) if ty.qself.is_none() => Some(names_of(&ty.path)),
            _ => None,
        };
        // In `type Name<T> = T;`, the path names no item.
        let target = target.filter(|target| {
            let mut params = item.generics.type_params();
            !params.any(|param| target.first().is_some_and(|first| param.ident == *first))
        });
        match target {
            Some(path) => {
                let name = bare(&item.ident.to_string()).to_string();
                self.aliases.insert(name, (path, is_public(&item.vis)));
            }
            None => declare(&mut self.types, &item.ident, LocalItem::Type, &item.vis),
        }
    }

    /// Adds what another declaration of the same `mod` declares.
    fn merge(&mut self, other: Self) {
        for (name, declared) in other.values {
            put(&mut self.values, name, declared);
        }
        for (name, declared) in other.types {
            put(&mut self.types, name, declared);
        }
        self.uses.names.extend(other.uses.names);
        self.uses.globs.extend(other.uses.globs);
        self.public_uses.names.extend(other.public_uses.names);
        self.public_uses.globs.extend(other.public_uses.globs);
        self.aliases.extend(other.aliases);
    }
}

fn is_public(vis: &syn::Visibility) -> bool {
    match vis {
        syn::Visibility::Public(_) => true,
        syn::Visibility::Restricted(within) => !within.path.is_ident("self"),
        syn::Visibility::Inherited => false,
    }
}

fn declare(
    table: &mut HashMap<String, Declared>,
    name: &syn::Ident,
    item: LocalItem,
    vis: &syn::Visibility,
) {
    let declared = Declared {
        item,
        is_public: is_public(vis),
    };
    put(table, bare(&name.to_string()).to_string(), declared);
}

fn put(table: &mut HashMap<String, Declared>, name: String, declared: Declared) {
    match table.entry(name) {
        Entry::Vacant(entry) => {
            entry.insert(declared);
        }
        Entry::Occupied(mut entry) => {
            let held = entry.get_mut();
            held.is_public |= declared.is_public;
            held.item.join(declared.item);
        }
    }
}

struct Frame {
    scope: Rc<BlockScope>,
    /// The number of variables bound around it.
    bound: usize,
}

/// One lookup.
#[derive(Default)]
struct Lookup {
    /// The `use`s being followed, by their scope and the name they import.
    followed: BTreeSet<(usize, String)>,
    /// The number of `use ..::*` being looked through.
    globs_open: usize,
    /// What a `use ..::*` of another crate, which rsfx does not read, may import by the name.
    unknown: Vec<Found>,
}

/// Where a lookup ends.
enum Walked {
    Local(LocalItem),
    /// Not of the body: the path to resolve from the module.
    Written(Vec<String>),
    /// What a `use ..::*` of the body imports from outside of it: the path through the glob, and
    /// its candidates.
    Imported(Vec<String>, Vec<Found>),
    /// A `mod` of the body has nothing by the name.
    Nothing,
}

/// The scopes around the current place in a body of a function of `module`, the innermost last.
pub struct Scopes<'a> {
    symbols: &'a Symbols,
    module: &'a str,
    frames: Vec<Frame>,
}

impl<'a> Scopes<'a> {
    pub fn new(symbols: &'a Symbols, module: &'a str) -> Self {
        Self {
            symbols,
            module,
            frames: Vec::new(),
        }
    }

    pub fn module(&self) -> &'a str {
        self.module
    }

    /// Enters a block, around which `bound` variables are bound.
    pub fn enter_block(&mut self, block: &syn::Block, bound: usize) {
        let scope = BlockScope::of_block(block, self.symbols, self.module);
        self.enter(scope, bound);
    }

    /// Enters a `mod` of a body, around which `bound` variables are bound: it sees none of them.
    pub fn enter_module(&mut self, items: &[Item], bound: usize) {
        let scope = BlockScope::of_module(items, self.symbols, self.module);
        self.enter(scope, bound);
    }

    fn enter(&mut self, scope: BlockScope, bound: usize) {
        self.frames.push(Frame {
            scope: Rc::new(scope),
            bound,
        });
    }

    /// Leaves the innermost scope.
    pub fn leave(&mut self) {
        self.frames.pop();
    }

    /// The number of scopes around the current place.
    pub fn depth(&self) -> usize {
        self.frames.len()
    }

    /// For a caller that numbers the variables of a function in a body from zero: until
    /// [`Self::restore`], each of them is bound inside every scope there is now.
    pub fn detach(&mut self) -> Vec<usize> {
        let frames = self.frames.iter_mut();
        frames
            .map(|frame| std::mem::take(&mut frame.bound))
            .collect()
    }

    /// Undoes [`Self::detach`].
    pub fn restore(&mut self, bounds: Vec<usize>) {
        for (frame, bound) in self.frames.iter_mut().zip(bounds) {
            frame.bound = bound;
        }
    }

    /// What a path names here. Variables are not looked at: see [`Self::hides_variable`].
    pub fn resolve(&self, path: &[String], namespace: Namespace) -> Resolved {
        let mut lookup = Lookup::default();
        let mut found = match self.walk(&self.chain(), path, namespace, &mut lookup) {
            Walked::Local(item) => return Resolved::Local(item),
            Walked::Written(path) => self.symbols.expand(&path, self.module),
            Walked::Imported(_, found) => found,
            Walked::Nothing => Vec::new(),
        };
        found.append(&mut lookup.unknown);
        Resolved::Outside(found)
    }

    /// Whether `name` as a value is not the variable number `var`: a block entered since it was
    /// bound declares or imports the name, or a `mod` was.
    pub fn hides_variable(&self, name: &str, var: usize) -> bool {
        let from = self.frames.partition_point(|frame| frame.bound <= var);
        self.hides_since(name, from)
    }

    /// The same for a parameter of a function in a body, which is bound where there were `depth`
    /// scopes.
    pub fn hides_since(&self, name: &str, depth: usize) -> bool {
        if depth >= self.frames.len() {
            return false;
        }
        let chain = self.chain();
        let path = [name.to_string()];
        (depth..chain.len()).rev().any(|at| {
            let mut lookup = Lookup::default();
            let within = &chain[..=at];
            let own = self.in_scope(within, &path, Namespace::Value, false, &mut lookup);
            chain[at].is_module || own.is_some()
        })
    }

    fn chain(&self) -> Vec<Rc<BlockScope>> {
        let frames = self.frames.iter();
        frames.map(|frame| Rc::clone(&frame.scope)).collect()
    }

    /// Looks a path up as code in the innermost scope of `chain` writes it.
    fn walk(
        &self,
        chain: &[Rc<BlockScope>],
        path: &[String],
        namespace: Namespace,
        lookup: &mut Lookup,
    ) -> Walked {
        match path.first().map(String::as_str) {
            None => return Walked::Nothing,
            Some("self" | "super") => return self.relative(chain, path, namespace, lookup),
            Some(_) => {}
        }
        for at in (0..chain.len()).rev() {
            if let Some(walked) = self.in_scope(&chain[..=at], path, namespace, false, lookup) {
                return walked;
            }
            if chain[at].is_module {
                break;
            }
        }
        Walked::Written(path.to_vec())
    }

    /// `self::` and `super::` are of a `mod`: the blocks in it do not count.
    fn relative(
        &self,
        chain: &[Rc<BlockScope>],
        path: &[String],
        namespace: Namespace,
        lookup: &mut Lookup,
    ) -> Walked {
        let mods: Vec<usize> = (0..chain.len()).filter(|at| chain[*at].is_module).collect();
        // The number of `mod`s of the body around the place the path leads to.
        let mut level = mods.len();
        let mut rest = path;
        while level > 0
            && let Some((first, behind)) = rest.split_first()
            && matches!(first.as_str(), "self" | "super")
        {
            level -= usize::from(first == "super");
            rest = behind;
        }
        let Some(&at) = level.checked_sub(1).and_then(|below| mods.get(below)) else {
            // From the module of the function on, the path is as `Symbols` reads it.
            let mut written = rest.to_vec();
            if !matches!(written.first().map(String::as_str), Some("self" | "super")) {
                written.insert(0, "self".to_string());
            }
            return Walked::Written(written);
        };
        if rest.is_empty() {
            return Walked::Local(LocalItem::Module(Rc::clone(&chain[at])));
        }
        self.in_scope(&chain[..=at], rest, namespace, false, lookup)
            .unwrap_or(Walked::Nothing)
    }

    /// What the innermost scope of `chain` itself has by the first name of a path (`None`:
    /// nothing). `public_only`: what a `use ..::*` from outside of the `mod` sees.
    fn in_scope(
        &self,
        chain: &[Rc<BlockScope>],
        path: &[String],
        namespace: Namespace,
        public_only: bool,
        lookup: &mut Lookup,
    ) -> Option<Walked> {
        let scope = chain.last()?;
        let (first, rest) = path.split_first()?;
        let name = bare(first);
        let is_type = !rest.is_empty() || namespace == Namespace::Type;
        let table = if is_type { &scope.types } else { &scope.values };
        let declared = table.get(name);
        if let Some(declared) = declared.filter(|one| one.is_public || !public_only) {
            return Some(self.behind(chain, &declared.item, rest, namespace, lookup));
        }
        let uses = if public_only {
            &scope.public_uses
        } else {
            &scope.uses
        };
        let alias = scope.aliases.get(name);
        let alias = alias.filter(|(_, is_public)| is_type && (*is_public || !public_only));
        let target = alias
            .map(|(target, _)| target)
            .or_else(|| uses.names.get(first));
        if let Some(target) = target {
            let followed = (Rc::as_ptr(scope).addr(), name.to_string());
            if lookup.followed.insert(followed.clone()) {
                let through: Vec<String> = target.iter().chain(rest).cloned().collect();
                let walked = self.walk(chain, &through, namespace, lookup);
                lookup.followed.remove(&followed);
                return Some(walked);
            }
        }
        if lookup.globs_open >= MAX_GLOBS {
            return None;
        }
        for glob in &uses.globs {
            lookup.globs_open += 1;
            let walked = self.through_glob(chain, glob, path, namespace, lookup);
            lookup.globs_open -= 1;
            if walked.is_some() {
                return walked;
            }
        }
        None
    }

    /// What `rest` names behind an item that the innermost scope of `chain` declares.
    fn behind(
        &self,
        chain: &[Rc<BlockScope>],
        item: &LocalItem,
        rest: &[String],
        namespace: Namespace,
        lookup: &mut Lookup,
    ) -> Walked {
        if rest.is_empty() {
            return Walked::Local(item.clone());
        }
        match item {
            LocalItem::Module(inside) => {
                let chain = entered(chain, inside);
                self.in_scope(&chain, rest, namespace, false, lookup)
                    .unwrap_or(Walked::Nothing)
            }
            // What a type has by that name is not looked into: it is of the body all the same.
            _ => Walked::Local(LocalItem::Type),
        }
    }

    /// What `use glob::*;` in the innermost scope of `chain` imports by the first name of a path
    /// (`None`: nothing that rsfx knows).
    fn through_glob(
        &self,
        chain: &[Rc<BlockScope>],
        glob: &[String],
        path: &[String],
        namespace: Namespace,
        lookup: &mut Lookup,
    ) -> Option<Walked> {
        // What may be imported on the way to the module of the glob is not of this name.
        let unknown = std::mem::take(&mut lookup.unknown);
        let target = self.walk(chain, glob, Namespace::Type, lookup);
        lookup.unknown = unknown;
        let glob = match target {
            Walked::Local(LocalItem::Module(inside)) => {
                // Around the place of the glob, its private items are seen as well.
                let around = chain.iter().position(|one| Rc::ptr_eq(one, &inside));
                let chain = match around {
                    Some(at) => chain[..=at].to_vec(),
                    None => entered(chain, &inside),
                };
                return self.in_scope(&chain, path, namespace, around.is_none(), lookup);
            }
            // The variants of an `enum` of the body are not recorded.
            Walked::Local(_) | Walked::Nothing => return None,
            Walked::Written(glob) | Walked::Imported(glob, _) => glob,
        };
        let symbols = self.symbols;
        let brought = symbols.expand_glob(&glob, path.get(..1)?, self.module);
        let or_module = path.len() > 1 || namespace == Namespace::Type;
        match symbols.glob_imports(&brought, self.module, or_module) {
            Some(true) => {
                let found = symbols.expand_glob(&glob, path, self.module);
                let through = glob.iter().chain(path).cloned().collect();
                Some(Walked::Imported(through, found))
            }
            Some(false) => None,
            None => {
                let found = symbols.expand_glob(&glob, path, self.module);
                lookup.unknown.extend(found);
                None
            }
        }
    }
}

/// `chain` with the scope of a `mod` in it.
fn entered(chain: &[Rc<BlockScope>], inside: &Rc<BlockScope>) -> Vec<Rc<BlockScope>> {
    let mut chain = chain.to_vec();
    chain.push(Rc::clone(inside));
    chain
}

#[cfg(test)]
mod tests {
    use super::{LocalItem, Namespace, Resolved, Scopes};
    use crate::domain::symbols::Symbols;

    /// What the value `path` is inside these blocks, the innermost last.
    fn resolved(blocks: &[&str], path: &str) -> Resolved {
        let symbols = Symbols::default();
        let mut scopes = Scopes::new(&symbols, "");
        for block in blocks {
            scopes.enter_block(&syn::parse_str(block).unwrap(), 0);
        }
        let path: Vec<String> = path.split("::").map(str::to_string).collect();
        scopes.resolve(&path, Namespace::Value)
    }

    fn local(blocks: &[&str], path: &str) -> Option<LocalItem> {
        resolved(blocks, path).parts().1
    }

    fn outside(blocks: &[&str], path: &str) -> Vec<String> {
        let found = resolved(blocks, path).parts().0;
        found.iter().map(|one| one.path.join("::")).collect()
    }

    #[test]
    fn an_item_is_of_the_whole_block_and_of_its_namespace() {
        let block = r#"{ abs(); unsafe extern "C" { fn abs(); } mod abs {} }"#;
        assert!(matches!(local(&[block], "abs"), Some(LocalItem::Foreign)));
        assert!(local(&["{ mod abs {} }"], "abs").is_none());
    }

    #[test]
    fn an_inner_use_hides_an_outer_item() {
        let blocks = ["{ fn abs() {} }", "{ use m::abs; }"];
        assert_eq!(outside(&blocks, "abs"), ["m::abs"]);
    }

    #[test]
    fn a_use_reaches_a_mod_of_the_same_block() {
        let block = "{ mod c { pub fn abs() {} fn own() {} } use c::abs; }";
        assert!(matches!(
            local(&[block], "abs"),
            Some(LocalItem::Function(_))
        ));
        let globbed = "{ mod c { pub fn abs() {} fn own() {} } use c::*; }";
        assert!(matches!(
            local(&[globbed], "abs"),
            Some(LocalItem::Function(_))
        ));
        assert!(local(&[globbed], "own").is_none());
    }

    #[test]
    fn uses_that_name_one_another_end() {
        let block = "{ use b::x as a; use a::y as b; }";
        assert!(local(&[block], "a").is_none());
    }

    #[test]
    fn of_two_items_of_one_name_the_one_that_asks_for_an_effect_is_kept() {
        let block = r#"{
            #[cfg(a)] fn abs() {}
            #[cfg(b)] unsafe extern "C" { fn abs(); }
        }"#;
        assert!(matches!(local(&[block], "abs"), Some(LocalItem::Foreign)));
    }

    #[test]
    fn a_mod_sees_none_of_the_blocks_around_it() {
        let symbols = Symbols::default();
        let mut scopes = Scopes::new(&symbols, "");
        scopes.enter_block(&syn::parse_str("{ fn abs() {} }").unwrap(), 0);
        scopes.enter_module(&[], 1);
        let abs = ["abs".to_string()];
        assert!(scopes.resolve(&abs, Namespace::Value).parts().1.is_none());
        assert!(scopes.hides_variable("abs", 0));
    }
}
