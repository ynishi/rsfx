use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use proc_macro2::{TokenStream, TokenTree};
use quote::{ToTokens, quote};
use syn::parse::Parser;
use syn::spanned::Spanned;

use crate::domain::ast::{
    Attr, Contract, ContractKind, DocComment, Effect, FnDecl, Item, Program, Qualifiers, Visibility,
};
use crate::domain::changes::{Changes, IN_IMPL, Part, in_impl};
use crate::domain::flow::{Edits, capability_param};
use crate::domain::macros::Configured;
use crate::domain::opt_out::is_written_opt_out;
use crate::domain::parser::blank_opt_outs;
use crate::domain::symbols::{Open, Placed, Symbols, params_of, submodule};
use crate::domain::types::{Copies, copies};
use crate::domain::verus_lower::{names, where_at};
use crate::domain::word::Word;

/// Generated standard Rust source and its line mapping back to the `.rsfx` input.
#[derive(Debug, Clone)]
pub struct LoweredRust {
    pub code: String,
    pub span_map: BTreeMap<usize, usize>,
    /// The `.rsfx` file of the generated lines, keyed by the first generated line of each run of
    /// lines from one file.
    pub file_map: BTreeMap<usize, Option<String>>,
}

impl LoweredRust {
    /// Returns the map for the same code with `lines` lines inserted before it.
    pub fn shifted_by(mut self, lines: usize) -> Self {
        self.span_map = self
            .span_map
            .into_iter()
            .map(|(at, line)| (at + lines, line))
            .collect();
        self.file_map = self
            .file_map
            .into_iter()
            .map(|(at, file)| (at + lines, file))
            .collect();
        self
    }

    /// The `.rsfx` file and line nearest to a 1-based line of the generated Rust.
    pub fn map_to_source(&self, gen_line: usize) -> (Option<&str>, usize) {
        let Some((at, &line)) = self.span_map.range(..=gen_line).next_back() else {
            return (None, gen_line);
        };
        let file = self.file_map.range(..=at).next_back();
        (file.and_then(|(_, file)| file.as_deref()), line)
    }
}

/// Lower a checked `.rsfx` program to standard Rust compilable by `rustc`,
/// expanding `#[effect] trait` capabilities into explicit `&dyn Trait` parameters. This is the code
/// that the program runs as: it contains nothing of any `covers`.
pub fn lower_to_rust(program: &Program, changes: &Changes) -> LoweredRust {
    let symbols = Symbols::of(&Configured::of(program, None));
    lower_with(
        program,
        &symbols,
        changes,
        CoversIn::LeftOut,
        &BTreeMap::new(),
    )
}

/// How the `covers` clauses of a function are lowered to Rust.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CoversIn {
    /// They are omitted.
    LeftOut,
    /// rustc type-checks them; they do not run.
    Typed,
    /// They are evaluated after the `ensures` checks, and each result is reported to the runner of
    /// `rsfx test`, which must be present.
    Counted,
}

/// Returns the clauses that are checked when a function returns: its `ensures`, then its `covers`.
/// A function that has any is lowered with its body separate from the code that calls the body and
/// checks them.
pub fn checked_after(func: &FnDecl, covers: CoversIn) -> Vec<&Contract> {
    let kinds: &[ContractKind] = match covers {
        CoversIn::LeftOut => &[ContractKind::Ensures],
        CoversIn::Typed | CoversIn::Counted => &[ContractKind::Ensures, ContractKind::Covers],
    };
    let mut all = Vec::new();
    for kind in kinds {
        all.extend(func.contracts.iter().filter(|one| one.kind == *kind));
    }
    all
}

/// The identifier of a `covers` in the runner; `index` counts the `covers` of the function from 0.
/// The line number distinguishes functions that have the same path in one module (two `impl` blocks
/// of a generic type).
pub fn cover_id(placed: &Placed<'_>, index: usize) -> String {
    let (func, module) = (&*placed.func, &placed.module);
    let owner = placed.owner.as_ref().map_or("", Word::written);
    let of_trait = placed.trait_name.as_ref().map_or("", Word::written);
    let line = func.head_span.line;
    format!(
        "{module}::{owner}::{of_trait}::{}:{line}:{index}",
        func.name.written()
    )
}

/// Returns the name of the function that checks the postconditions of `func`. A `const fn` cannot
/// check them itself, so a separate non-`const` function does.
pub fn checking_name(func: &FnDecl, covers: CoversIn) -> Word {
    if func.qualifiers.is_const && !checked_after(func, covers).is_empty() {
        generated_name("checked", &func.name)
    } else {
        func.name.clone()
    }
}

/// Like [`lower_to_rust`], but lowers the `covers` as the argument `covers` says, and appends the
/// caller's text at the end of each module that `at_end` names. `symbols` are those of the program.
pub fn lower_with(
    program: &Program,
    symbols: &Symbols,
    changes: &Changes,
    covers: CoversIn,
    at_end: &BTreeMap<String, String>,
) -> LoweredRust {
    let mut out = String::new();
    let mut span_map = BTreeMap::new();
    let mut file_map = BTreeMap::from([(1, program.file.clone())]);
    let mut out_line = 1usize;

    out.push_str(
        "// Generated by rsfx compiler\n#![allow(non_snake_case, clippy::blocks_in_conditions, clippy::borrow_deref_ref)]\n",
    );
    out_line += 2;

    lower_items(
        program,
        "",
        symbols,
        changes,
        &mut Vec::new(),
        covers,
        at_end,
        &mut out,
        &mut span_map,
        &mut file_map,
        &mut out_line,
    );

    LoweredRust {
        code: out,
        span_map,
        file_map,
    }
}

#[allow(clippy::too_many_arguments)]
fn lower_items(
    program: &Program,
    module: &str,
    symbols: &Symbols,
    changes: &Changes,
    above: &mut Vec<usize>,
    covers: CoversIn,
    at_end: &BTreeMap<String, String>,
    out: &mut String,
    span_map: &mut BTreeMap<usize, usize>,
    file_map: &mut BTreeMap<usize, Option<String>>,
    out_line: &mut usize,
) {
    for (at, item) in program.items.iter().enumerate() {
        above.push(at);
        match item {
            Item::EffectAlias(_) => {}
            Item::ModDecl {
                docs,
                attrs,
                visibility,
                name,
                span,
                ..
            } => {
                lower_docs(docs, out, span_map, out_line);
                for line in attrs.lines() {
                    span_map.insert(*out_line, span.line);
                    out.push_str(line);
                    out.push('\n');
                    *out_line += 1;
                }
                span_map.insert(*out_line, span.line);
                out.push_str(&format!("{visibility}mod {};\n\n", name.written()));
                *out_line += 2;
            }
            Item::ModInline {
                docs,
                attrs,
                visibility,
                name,
                program: sub,
                span,
                ..
            } => {
                lower_docs(docs, out, span_map, out_line);
                for line in attrs.lines() {
                    span_map.insert(*out_line, span.line);
                    out.push_str(line);
                    out.push('\n');
                    *out_line += 1;
                }
                span_map.insert(*out_line, span.line);
                out.push_str(&format!("{visibility}mod {} {{\n", name.written()));
                *out_line += 1;
                let inner = submodule(module, name.key());
                file_map.insert(*out_line, symbols.file_of(&inner).map(str::to_string));
                lower_items(
                    sub, &inner, symbols, changes, above, covers, at_end, out, span_map, file_map,
                    out_line,
                );
                file_map.insert(*out_line, symbols.file_of(module).map(str::to_string));
                out.push_str("}\n\n");
                *out_line += 2;
            }
            Item::EffectTrait(decl) => {
                let mut edits = changes.at(above, Part::Whole).into_owned();
                for method in &decl.methods {
                    let caps = symbols.capabilities(&method.effects, &Open::new());
                    let params: Vec<String> = caps
                        .iter()
                        .map(|(effect, is_mut)| capability_param(effect, *is_mut, symbols))
                        .collect();
                    if !params.is_empty() {
                        let at = method.params_end;
                        let before = decl.raw_trait[..at].trim_end();
                        let comma = if before.ends_with(['(', ',']) {
                            ""
                        } else {
                            ", "
                        };
                        edits.insert((at, at, 0), format!("{comma}{}", params.join(", ")));
                    }
                    if let Some(body_range) = &method.body_range {
                        let inner = changes.at(above, Part::Default(method.params_end));
                        for ((start, end, about), replacement) in inner.into_owned() {
                            edits.insert(
                                (body_range.start + start, body_range.start + end, about),
                                replacement,
                            );
                        }
                    }
                }
                lower_docs(&decl.docs, out, span_map, out_line);
                let (mut raw_trait, mut blanked) = (decl.raw_trait.clone(), decl.blanked.clone());
                blank_opt_outs(&mut raw_trait, &mut blanked, false);
                let text = apply_edits(&raw_trait, &edits);
                let first = decl.span.line;
                lower_lines(&text, first, &blanked, out, span_map, out_line);
                out.push('\n');
                *out_line += 1;
            }
            Item::LinearStruct(decl, _) | Item::EffectStruct(decl) => {
                lower_docs(&decl.docs, out, span_map, out_line);
                let (text, first) = (&decl.raw_struct, decl.span.line);
                lower_lines(text, first, &decl.blanked, out, span_map, out_line);
                out.push('\n');
                *out_line += 1;
            }
            Item::RawRust {
                docs,
                text,
                blanked,
                span,
                ..
            } => {
                lower_docs(docs, out, span_map, out_line);
                let (mut text, mut blanked) = (text.clone(), blanked.clone());
                blank_opt_outs(&mut text, &mut blanked, false);
                let text = apply_edits(&text, &changes.at(above, Part::Whole));
                lower_lines(&text, span.line, &blanked, out, span_map, out_line);
                out.push('\n');
                *out_line += 1;
            }
            Item::ImplBlock(block) => {
                lower_docs(&block.docs, out, span_map, out_line);
                span_map.insert(*out_line, block.span.line);
                out.push_str(&format!("{} {{\n", block.header));
                *out_line += block.header.lines().count();
                lower_docs(&block.inner_docs, out, span_map, out_line);
                for (nth, member) in block.raw_items.iter().enumerate() {
                    lower_docs(&member.docs, out, span_map, out_line);
                    let edits = changes.at(above, Part::Member(nth));
                    let (mut text, mut blanked) = (member.text.clone(), BTreeSet::new());
                    blank_opt_outs(&mut text, &mut blanked, true);
                    let text = apply_edits(&in_impl(&text), &edits);
                    let (text, first) = (&text[IN_IMPL.len()..text.len() - 1], member.span.line);
                    lower_lines(text, first, &blanked, out, span_map, out_line);
                }
                for (nth, placed) in symbols.methods_of(block, module).iter().enumerate() {
                    let edits = changes.at(above, Part::Method(nth));
                    lower_function(placed, &edits, symbols, covers, out, span_map, out_line);
                    out.push('\n');
                    *out_line += 1;
                }
                out.push_str("}\n\n");
                *out_line += 2;
            }
            Item::Function(func) => {
                lower_function(
                    &Placed::function(func, module),
                    &changes.at(above, Part::Whole),
                    symbols,
                    covers,
                    out,
                    span_map,
                    out_line,
                );
                out.push('\n');
                *out_line += 1;
            }
        }
        above.pop();
    }
    if let Some(text) = at_end.get(module) {
        out.push_str(text);
        *out_line += text.matches('\n').count();
    }
}

/// Writes the doc comments of an item or a member and records the source line of each line.
fn lower_docs(
    docs: &[DocComment],
    out: &mut String,
    span_map: &mut BTreeMap<usize, usize>,
    out_line: &mut usize,
) {
    for doc in docs {
        let (text, first) = (&doc.text, doc.span.line);
        lower_lines(text, first, &BTreeSet::new(), out, span_map, out_line);
    }
}

/// Writes `text` and records the source line of each line; `first` is the source line of its first
/// line. A line in `blanked` is written without its leading whitespace, and omitted if nothing
/// remains.
fn lower_lines(
    text: &str,
    first: usize,
    blanked: &BTreeSet<usize>,
    out: &mut String,
    span_map: &mut BTreeMap<usize, usize>,
    out_line: &mut usize,
) {
    for (offset, line) in text.lines().enumerate() {
        let is_blanked = blanked.contains(&offset);
        let line = if is_blanked { line.trim_start() } else { line };
        if is_blanked && line.is_empty() {
            continue;
        }
        span_map.insert(*out_line, first + offset);
        out.push_str(line);
        out.push('\n');
        *out_line += 1;
    }
}

fn lower_function(
    placed: &Placed<'_>,
    edits: &Edits,
    symbols: &Symbols,
    covers: CoversIn,
    out: &mut String,
    span_map: &mut BTreeMap<usize, usize>,
    out_line: &mut usize,
) {
    let func = &*placed.func;
    let open = symbols.open_effects(func, &placed.module);
    let caps = symbols.capabilities(&func.effects, &open);
    let dyn_sig = capability_dyn_sig(&caps, symbols);
    let generics = if dyn_sig.is_empty() {
        func.generics.clone()
    } else {
        augment_fn_trait_bounds(&func.generics, &dyn_sig)
    };
    let params = augment_params(&func.params, &caps, symbols);
    let ret = match &func.return_type {
        Some(ty) => {
            let rewritten = if dyn_sig.is_empty() {
                ty.clone()
            } else if let Some(at) = where_at(ty) {
                format!(
                    "{}{}",
                    &ty[..at],
                    augment_fn_trait_bounds(&ty[at..], &dyn_sig)
                )
            } else {
                ty.clone()
            };
            format!(" -> {rewritten}")
        }
        None => String::new(),
    };
    // Docs and attributes go on the function that keeps the original name, which is written first.
    lower_docs(&func.docs, out, span_map, out_line);
    let is_of_rust = |attr: &&Attr| {
        !attr.is_property()
            && !attr.is_generator()
            && !attr.is_no_alloc()
            && !attr.is_no_swallow()
            && !attr.is_no_wildcard_match()
            && !is_written_opt_out(attr)
    };
    let post = Postconditions {
        contracts: Postcondition::all(checked_after(func, covers)),
        covers,
        placed,
    };
    let qualifiers = func.qualifiers;
    let is_const = qualifiers.is_const;
    let in_closure = body_in_closure(placed, covers);
    let is_split = !post.contracts.is_empty() && !in_closure;
    // For a split non-const fn, the public function is a wrapper and the body is in
    // `__rsfx_body_*`: omit `expect` on the wrapper so it checks the body alone without misfiring.
    // For a `const fn`, the public function holds the body and `__rsfx_checked_*` is the wrapper.
    let omit_expect_on_public = is_split && !is_const;
    for attr in func.attrs.iter().filter(is_of_rust) {
        if omit_expect_on_public {
            let Some(text) = without_expect(&attr.text) else {
                continue;
            };
            lower_lines(
                &text,
                attr.span.line,
                &BTreeSet::new(),
                out,
                span_map,
                out_line,
            );
        } else {
            lower_lines(
                &attr.text,
                attr.span.line,
                &BTreeSet::new(),
                out,
                span_map,
                out_line,
            );
        }
    }
    let head_line = func.head_span.line;
    let mut code = Code {
        out,
        span_map,
        out_line,
        last: func.body_span.line,
    };
    let head = |visibility: &Visibility, qualifiers: Qualifiers, name: &str, params: &str| {
        format!("{visibility}{qualifiers}fn {name}{generics}{params}{ret} {{\n")
    };
    // The attributes of the generated helper function, which may be unused: allow `dead_code`. The
    // program's own lint attributes come after that `allow`, so they take precedence. Keep `expect`
    // only when this generated function holds the body (non-const, or in a closure); omit it on
    // `__rsfx_checked_*` wrappers.
    let helper_attrs = format!(
        "#[allow(dead_code, clippy::all)]\n{}",
        kept_attrs(&func.attr_text(), !is_const || in_closure)
    );
    if post.contracts.is_empty() {
        code.put(
            &head(&func.visibility, qualifiers, func.name.written(), &params),
            head_line,
        );
        code.docs(&func.inner_docs);
        code.requires(func);
        code.body(func, edits);
        code.put("}\n", func.body_span.line);
        return;
    }
    let body_call = BodyCall::of(func, &params, &post.contracts);
    let outer_name = checking_name(func, covers);
    let outer_qualifiers = Qualifiers {
        is_const: false,
        ..qualifiers
    };
    // The original function, written here when a separate function does the checks.
    let has_checker = is_const && !placed.of_trait;
    if has_checker {
        code.put(
            &head(&func.visibility, qualifiers, func.name.written(), &params),
            head_line,
        );
        code.docs(&func.inner_docs);
        code.requires(func);
        code.body(func, edits);
        // The checking function is as visible as the original: hide it from rustdoc, which also
        // satisfies `missing_docs`.
        code.put(
            &format!("}}\n#[doc(hidden)]\n{helper_attrs}"),
            func.body_span.line,
        );
    }
    if in_closure {
        let (words, name) = match has_checker {
            true => (outer_qualifiers, &outer_name),
            false => (qualifiers, &func.name),
        };
        code.put(
            &head(&func.visibility, words, name.written(), &params),
            head_line,
        );
        if !has_checker {
            code.docs(&func.inner_docs);
        }
        code.requires(func);
        code.olds(&post);
        let rebinds = body_call.keep_names(&mut code, head_line);
        let returns = func
            .return_type
            .as_deref()
            .map(|ty| ty.split_at(where_at(ty).unwrap_or(ty.len())).0);
        let returns = returns
            .filter(|ty| !names(ty, &Word::from_source("impl")))
            .map_or(String::new(), |ty| format!(" -> {ty}"));
        let (is_async, wait) = if qualifiers.is_async {
            ("async ", ".await")
        } else {
            ("", "")
        };
        code.put(&format!("    #[allow(clippy::redundant_closure_call)]\n    let result = ({is_async}||{returns} {{\n"), head_line);
        body_call.reborrow(&mut code, head_line);
        code.body(func, edits);
        code.put(&format!("    }})(){wait};\n"), func.body_span.line);
        body_call.check(&mut code, func, &post, &rebinds);
        code.put("    result\n}\n", func.body_span.line);
        return;
    }
    let body_name = if is_const {
        func.name.clone()
    } else {
        generated_name("body", &func.name)
    };
    code.put(
        &head(
            &func.visibility,
            outer_qualifiers,
            outer_name.written(),
            &body_call.params,
        ),
        head_line,
    );
    if !is_const {
        code.docs(&func.inner_docs);
    }
    // A destructuring parameter binds its names only in the body function.
    let in_body = body_call
        .args
        .iter()
        .any(|arg| arg.starts_with("__rsfx_arg"));
    // A `const fn` asserts its `requires` itself. With an `old(..)`, they are asserted here too,
    // before the `old(..)` is evaluated.
    let has_olds = post.contracts.iter().any(|one| !one.before.is_empty());
    if !in_body && (!is_const || has_olds) {
        code.requires(func);
    }
    code.olds(&post);
    let rebinds = body_call.keep(&mut code, head_line);
    let on = match (body_call.has_self, &placed.owner) {
        (true, _) => "self.",
        (false, Some(_)) => "Self::",
        (false, None) => "",
    };
    let mut call = format!(
        "{on}{}{}({})",
        body_name.written(),
        body_call.generics,
        body_call.args.join(", ")
    );
    if qualifiers.is_unsafe {
        call = format!("unsafe {{ {call} }}");
    }
    if qualifiers.is_async {
        call.push_str(".await");
    }
    code.put(
        &format!("    #[allow(clippy::let_unit_value)]\n    let result = {call};\n"),
        head_line,
    );
    body_call.check(&mut code, func, &post, &rebinds);
    code.put("    result\n}\n", func.body_span.line);
    if !is_const {
        code.put(&helper_attrs, head_line);
        // Only the checking function calls the body function.
        let inner = &Visibility::Private;
        code.put(
            &head(inner, qualifiers, body_name.written(), &params),
            head_line,
        );
        if in_body {
            code.requires(func);
        }
        code.body(func, edits);
        code.put("}\n", func.body_span.line);
    }
}

/// Whether the body of a function with postconditions is lowered to a closure inside it, not to a
/// separate function. A trait method needs this, because its trait `impl` may not contain an extra
/// function. So does an `old(..)` in a function with a destructuring parameter: only the original
/// signature binds those names before the body runs.
pub fn body_in_closure(placed: &Placed<'_>, covers: CoversIn) -> bool {
    let checked = checked_after(&placed.func, covers);
    if placed.of_trait {
        return !checked.is_empty();
    }
    let destructures = |param: &syn::PatType| binding_name(&param.pat).is_none();
    checked.iter().any(|one| !one.before().is_empty())
        && params_of(&placed.func).typed.iter().any(destructures)
}

/// The name that a parameter binds, if its pattern is a plain identifier.
fn binding_name(pat: &syn::Pat) -> Option<String> {
    match pat {
        syn::Pat::Ident(name) if name.subpat.is_none() => {
            Some(Word::of(&name.ident).written().to_string())
        }
        _ => None,
    }
}

/// The name of a helper function generated for the function `name`. The leading underscores of
/// `name` are counted in the prefix, because a name with `__` inside is not snake case, which a
/// lint of the program may deny.
fn generated_name(kind: &str, name: &Word) -> Word {
    let name = name.stem();
    let bare = name.trim_start_matches('_');
    Word::from_source(&match name.len() - bare.len() {
        0 => format!("__rsfx_{kind}_{name}"),
        more => format!("__rsfx_{kind}_{more}_{bare}"),
    })
}

/// The attributes of a function that also apply to its helper function: `cfg`, which decides
/// whether it exists, and the attributes about the code of the body. The others are about the
/// function's name and callers, or are attribute macros, which are expanded once. In a trait
/// `impl` the body is a closure, which gets none of them.
fn kept_attrs(attrs: &str, keep_expect: bool) -> String {
    let is_kept = |name: &str| {
        matches!(
            name,
            "cfg" | "allow" | "warn" | "deny" | "forbid" | "target_feature" | "track_caller"
        ) || (keep_expect && name == "expect")
    };
    let parsed = syn::Attribute::parse_outer
        .parse_str(attrs)
        .unwrap_or_default();
    parsed
        .iter()
        .filter_map(|attr| filter_attr(attr.meta.to_token_stream(), &is_kept))
        .map(|kept| format!("{}\n", quote!(#[#kept])))
        .collect()
}

/// The attribute for a generated wrapper that does not hold the body: `expect` is omitted so it
/// stays on the body function alone. `None` if nothing remains.
fn without_expect(attr: &str) -> Option<String> {
    let Ok(parsed) = syn::Attribute::parse_outer.parse_str(attr) else {
        return Some(attr.to_string());
    };
    let [parsed] = parsed.as_slice() else {
        return Some(attr.to_string());
    };
    let own = parsed.meta.to_token_stream();
    let kept = filter_attr(own.clone(), &|name| name != "expect")?;
    if kept.to_string() == own.to_string() {
        Some(attr.to_string())
    } else {
        Some(quote!(#[#kept]).to_string())
    }
}

/// Filter an attribute (without its `#[ ]`) by `is_kept`; of a `cfg_attr`, only the parts that
/// match. Never rewrites one attribute into another.
fn filter_attr(attr: TokenStream, is_kept: &impl Fn(&str) -> bool) -> Option<TokenStream> {
    let tokens: Vec<TokenTree> = attr.into_iter().collect();
    let Some(TokenTree::Ident(name)) = tokens.first() else {
        return is_kept("").then(|| tokens.into_iter().collect());
    };
    if matches!(tokens.get(1), Some(TokenTree::Punct(p)) if p.as_char() == ':') {
        return is_kept("").then(|| tokens.into_iter().collect());
    }
    let name = Word::of(name);
    let name = name.key();
    if name == "cfg_attr"
        && let [_, TokenTree::Group(group)] = tokens.as_slice()
    {
        let inner: Vec<TokenTree> = group.stream().into_iter().collect();
        let is_comma =
            |token: &TokenTree| matches!(token, TokenTree::Punct(p) if p.as_char() == ',');
        let mut parts = inner
            .split(is_comma)
            .map(|part| part.iter().cloned().collect::<TokenStream>());
        let when = parts.next()?;
        let kept: Vec<TokenStream> = parts
            .filter(|part| !part.is_empty())
            .filter_map(|part| filter_attr(part, is_kept))
            .collect();
        return (!kept.is_empty()).then(|| quote!(cfg_attr(#when, #(#kept),*)));
    }
    is_kept(name).then(|| tokens.into_iter().collect())
}

/// Writes the generated Rust and records the source line of each line.
struct Code<'a> {
    out: &'a mut String,
    span_map: &'a mut BTreeMap<usize, usize>,
    out_line: &'a mut usize,
    /// The line of the function body: `put` maps no line to a later source line than this.
    last: usize,
}

impl Code<'_> {
    /// Appends `text`, which ends with a newline. Its lines map to the source lines from `first`
    /// on, capped at `last`.
    fn put(&mut self, text: &str, first: usize) {
        self.lines(text, |offset, last| (first + offset).min(last.max(first)));
    }

    fn lines(&mut self, text: &str, source: impl Fn(usize, usize) -> usize) {
        for offset in 0..text.matches('\n').count() {
            self.span_map
                .insert(*self.out_line, source(offset, self.last));
            *self.out_line += 1;
        }
        self.out.push_str(text);
    }

    fn docs(&mut self, docs: &[DocComment]) {
        lower_docs(docs, self.out, self.span_map, self.out_line);
    }

    fn requires(&mut self, func: &FnDecl) {
        for contract in func
            .contracts
            .iter()
            .filter(|contract| contract.kind == ContractKind::Requires)
        {
            self.assert(contract, &contract.expr);
        }
    }

    fn assert(&mut self, contract: &Contract, expr: &str) {
        let message = format!("rsfx {} failed: {}", contract.kind.word(), contract.expr);
        let check = format!("    ::core::assert!({expr}, \"{{}}\", {message:?});\n");
        self.lines(&check, |offset, _| contract.span.line + offset);
    }

    /// Writes one `covers`, identified by `id` in the runner. `allow(unused_parens)`: parentheses
    /// around the expression come from the program, and no lint may report them inside the braces
    /// generated here.
    fn cover(&mut self, contract: &Contract, expr: &str, covers: CoversIn, id: &str) {
        let seen = format!("|| -> ::core::primitive::bool {{ {expr} }}");
        let check = match covers {
            CoversIn::LeftOut => return,
            CoversIn::Typed => format!("    #[allow(unused_parens)] let _ = {seen};\n"),
            CoversIn::Counted => {
                format!(
                    "    #[allow(unused_parens)] crate::__rsfx::__rsfx_cover({id:?}, {seen});\n"
                )
            }
        };
        self.lines(&check, |offset, _| contract.span.line + offset);
    }

    /// Writes the `let` of each `old(..)`: it is evaluated once, and only where it is checked.
    fn olds(&mut self, post: &Postconditions<'_>) {
        for one in post.contracts.iter().flat_map(|checked| &checked.before) {
            self.lines("    #[cfg(debug_assertions)]\n", |_, _| one.line);
            let kept = format!("    let {} = {};\n", one.name, one.value);
            self.lines(&kept, |offset, _| one.line + offset);
        }
    }

    fn keep(&mut self, to: &str, from: &str, line: usize) {
        self.put(
            &format!("    #[cfg(debug_assertions)]\n    let {to} = {from}.clone();\n"),
            line,
        );
    }

    /// The body without its braces.
    fn body(&mut self, func: &FnDecl, edits: &Edits) {
        let body = apply_edits(&func.body, edits);
        let inner = body
            .strip_prefix('{')
            .and_then(|s| s.strip_suffix('}'))
            .unwrap_or(&body);
        for (offset, line) in inner.lines().enumerate() {
            if line.trim().is_empty() && offset == 0 {
                continue;
            }
            self.lines(&format!("{line}\n"), |_, _| func.body_span.line + offset);
        }
    }
}

/// The clauses that are checked when a function returns.
struct Postconditions<'a> {
    /// See [`checked_after`].
    contracts: Vec<Postcondition<'a>>,
    covers: CoversIn,
    placed: &'a Placed<'a>,
}

/// A contract that is checked when a function returns.
struct Postcondition<'a> {
    contract: &'a Contract,
    /// The expression to check: each `old(..)` is replaced with the name of the variable that holds
    /// its value.
    expr: String,
    before: Vec<Before<'a>>,
}

/// One `old(..)` expression.
struct Before<'a> {
    /// The variable that holds its value.
    name: String,
    value: &'a str,
    /// The line the `old(..)` starts on.
    line: usize,
}

impl<'a> Postcondition<'a> {
    /// The postconditions of one function; its `old(..)`s are numbered across all of them.
    fn all(contracts: Vec<&'a Contract>) -> Vec<Self> {
        let mut count = 0;
        let of = |contract: &'a Contract| {
            let text = contract.expr.as_str();
            let lines = |of: &str| of.matches('\n').count();
            let mut expr = String::new();
            let mut done = 0;
            let mut before = Vec::new();
            for old in contract.before() {
                let name = format!("__rsfx_old_{count}");
                count += 1;
                expr.push_str(&text[done..old.whole.start]);
                expr.push_str(&name);
                // Keep the text after the `old(..)` on its source line.
                expr.push_str(&"\n".repeat(lines(&text[old.whole.clone()])));
                done = old.whole.end;
                // `old(n)as u64`
                if text[done..].starts_with(|ch: char| ch.is_alphanumeric() || ch == '_') {
                    expr.push(' ');
                }
                before.push(Before {
                    name,
                    value: &text[old.inner.clone()],
                    line: contract.span.line + lines(&text[..old.whole.start]),
                });
            }
            expr.push_str(&text[done..]);
            Self {
                contract,
                expr,
                before,
            }
        };
        contracts.into_iter().map(of).collect()
    }
}

/// How a function with an `ensures` or a `covers` calls its own body, and what it saves for the
/// checks: a contract refers to the arguments as they were on entry (for a `&mut`, to the referent
/// as it is at the time of the check). An `old(..)` is evaluated before the call, and an argument
/// that occurs only in `old(..)` is not cloned.
struct BodyCall {
    has_self: bool,
    /// The parameter list of the calling function, where every parameter has a plain name.
    params: String,
    args: Vec<String>,
    /// `::<T, N>`
    generics: String,
    kept: Vec<SavedArg>,
    /// The `&mut` parameters that a contract mentions, each with whether the binding is `mut`.
    /// Empty when there is no `old(..)`.
    mut_refs: Vec<(Word, bool)>,
}

/// An argument that a contract mentions.
struct SavedArg {
    /// Its name in the signature of the calling function.
    arg: String,
    /// Its pattern in the original signature.
    pat: String,
    names: Vec<Word>,
    /// Whether the call moves it.
    is_taken: bool,
}

impl BodyCall {
    fn of(func: &FnDecl, params: &str, post: &[Postcondition<'_>]) -> Self {
        let mentions = |name: &Word| post.iter().any(|checked| names(&checked.expr, name));
        let this_name = Word::from_source("self");
        let inner = params
            .strip_prefix('(')
            .and_then(|s| s.strip_suffix(')'))
            .unwrap_or("");
        let mut call = Self {
            has_self: false,
            params: String::new(),
            args: Vec::new(),
            generics: generic_args(&func.generics),
            kept: Vec::new(),
            mut_refs: Vec::new(),
        };
        let has_olds = post.iter().any(|checked| !checked.before.is_empty());
        let mut heads = Vec::new();
        for (at, text) in split_params_top_level(inner)
            .into_iter()
            .map(str::trim)
            .enumerate()
        {
            match syn::parse_str::<syn::FnArg>(text) {
                Ok(syn::FnArg::Receiver(this)) => {
                    call.has_self = true;
                    if this.reference.is_none() && mentions(&this_name) {
                        call.kept.push(SavedArg {
                            arg: "self".to_string(),
                            pat: "__rsfx_self".to_string(),
                            names: vec![this_name.clone()],
                            is_taken: true,
                        });
                    }
                    heads.push(text.strip_prefix("mut ").unwrap_or(text).to_string());
                }
                Ok(syn::FnArg::Typed(param)) => {
                    let ty = &text[param.ty.span().byte_range()];
                    let pat = &text[param.pat.span().byte_range()];
                    let arg = binding_name(&param.pat).unwrap_or_else(|| format!("__rsfx_arg{at}"));
                    let mut bound = Vec::new();
                    idents(pat.parse().unwrap_or_default(), &mut bound);
                    bound.retain(|name| mentions(name));
                    if has_olds {
                        mut_ref_names(&param.pat, &param.ty, &mut call.mut_refs);
                    }
                    if !bound.is_empty() {
                        call.kept.push(SavedArg {
                            is_taken: !usable_after_pass(&param.ty),
                            arg: arg.clone(),
                            pat: pat.to_string(),
                            names: bound,
                        });
                    }
                    heads.push(format!("{arg}: {ty}"));
                    call.args.push(arg);
                }
                Err(_) => {}
            }
        }
        call.mut_refs.retain(|(name, _)| mentions(name));
        call.params = format!("({})", heads.join(", "));
        call
    }

    /// Saves the arguments before the call. Returns the `let` statements that bind, for the
    /// contracts, the names of the original patterns.
    fn keep(&self, code: &mut Code<'_>, line: usize) -> Vec<String> {
        let mut rebinds = Vec::new();
        for (at, kept) in self.kept.iter().enumerate() {
            let is_self = kept.arg == "self";
            let to = if is_self {
                kept.pat.clone()
            } else {
                format!("__rsfx_kept{at}")
            };
            if kept.is_taken {
                code.keep(&to, &kept.arg, line);
            }
            if !is_self && (kept.is_taken || kept.pat != kept.arg) {
                rebinds.push(format!(
                    "let {} = {};",
                    kept.pat,
                    if kept.is_taken { &to } else { &kept.arg }
                ));
            }
        }
        rebinds
    }

    /// Writes, at the start of a closure body, a reborrow of each `&mut` parameter: the body may
    /// move the reference away, and the contract needs its referent afterwards.
    fn reborrow(&self, code: &mut Code<'_>, line: usize) {
        for (name, is_mut) in &self.mut_refs {
            let word = if *is_mut { "mut " } else { "" };
            let name = name.written();
            code.put(&format!("    let {word}{name} = &mut *{name};\n"), line);
        }
    }

    /// Like `keep`, for a body that is inside the function itself and may also modify its
    /// arguments.
    fn keep_names(&self, code: &mut Code<'_>, line: usize) -> Vec<String> {
        let mut rebinds = Vec::new();
        for kept in self
            .kept
            .iter()
            .filter(|kept| kept.is_taken || kept.pat.contains("mut "))
        {
            let is_mut_ref = |name: &&Word| self.mut_refs.iter().any(|(it, _)| it == *name);
            for name in kept.names.iter().filter(|name| !is_mut_ref(name)) {
                if name == "self" {
                    code.keep(&kept.pat, name.written(), line);
                } else {
                    let (to, name) = (format!("__rsfx_kept_{}", name.stem()), name.written());
                    code.keep(&to, name, line);
                    rebinds.push(format!("let {name} = {to};"));
                }
            }
        }
        rebinds
    }

    /// Writes the checks that follow the call.
    fn check(
        &self,
        code: &mut Code<'_>,
        func: &FnDecl,
        post: &Postconditions<'_>,
        rebinds: &[String],
    ) {
        code.put(
            &format!(
                "    #[cfg(debug_assertions)]\n    {{ {}\n",
                rebinds.join(" ")
            ),
            func.head_span.line,
        );
        let takes_self = self.kept.iter().any(|kept| kept.arg == "self");
        let mut covered = 0;
        for Postcondition { contract, expr, .. } in &post.contracts {
            let expr = if takes_self {
                renamed(expr, &Word::from_source("self"), "__rsfx_self")
            } else {
                expr.clone()
            };
            if contract.kind == ContractKind::Covers {
                let id = cover_id(post.placed, covered);
                covered += 1;
                code.cover(contract, &expr, post.covers, &id);
            } else {
                code.assert(contract, &expr);
            }
        }
        code.put("    }\n", func.body_span.line);
    }
}

/// Collects the names that a pattern binds to a whole `&mut` reference, each with whether the
/// binding is `mut`.
fn mut_ref_names(pat: &syn::Pat, ty: &syn::Type, out: &mut Vec<(Word, bool)>) {
    match (pat, ty) {
        (syn::Pat::Paren(pat), _) => mut_ref_names(&pat.pat, ty, out),
        (_, syn::Type::Paren(ty)) => mut_ref_names(pat, &ty.elem, out),
        (syn::Pat::Ident(name), syn::Type::Reference(ty))
            if ty.mutability.is_some() && name.by_ref.is_none() && name.subpat.is_none() =>
        {
            out.push((Word::of(&name.ident), name.mutability.is_some()));
        }
        (syn::Pat::Tuple(pats), syn::Type::Tuple(types)) => {
            let is_rest = |pat: &syn::Pat| matches!(pat, syn::Pat::Rest(_));
            if !pats.elems.iter().any(is_rest) {
                let both = pats.elems.iter().zip(&types.elems);
                both.for_each(|(pat, ty)| mut_ref_names(pat, ty, out));
            }
        }
        _ => {}
    }
}

/// Whether an argument of this type is still usable after it is passed to a call: it is a reference
/// or `Copy`.
fn usable_after_pass(ty: &syn::Type) -> bool {
    match ty {
        syn::Type::Reference(_) => true,
        syn::Type::Paren(inner) => usable_after_pass(&inner.elem),
        syn::Type::Tuple(parts) => parts.elems.iter().all(usable_after_pass),
        _ => copies(ty) == Copies::Yes,
    }
}

/// The type and const parameters of a function, as the turbofish of a call.
fn generic_args(generics: &str) -> String {
    let Ok(read) = syn::parse_str::<syn::ItemFn>(&format!("fn f{generics}() {{}}")) else {
        return String::new();
    };
    let args = read
        .sig
        .generics
        .params
        .iter()
        .filter_map(|param| match param {
            syn::GenericParam::Type(param) => Some(Word::of(&param.ident).written().to_string()),
            syn::GenericParam::Const(param) => Some(Word::of(&param.ident).written().to_string()),
            syn::GenericParam::Lifetime(_) => None,
        });
    let args: Vec<String> = args.collect();
    if args.is_empty() {
        String::new()
    } else {
        format!("::<{}>", args.join(", "))
    }
}

/// Collects the identifiers in a token stream.
fn idents(tokens: TokenStream, out: &mut Vec<Word>) {
    for token in tokens {
        match token {
            TokenTree::Group(group) => idents(group.stream(), out),
            TokenTree::Ident(name) => out.push(Word::of(&name)),
            _ => {}
        }
    }
}

/// Returns `expr` with the identifier `from` replaced with `to`.
pub fn renamed(expr: &str, from: &Word, to: &str) -> String {
    fn places(tokens: TokenStream, name: &Word, out: &mut Vec<Range<usize>>) {
        for token in tokens {
            match token {
                TokenTree::Group(group) => places(group.stream(), name, out),
                TokenTree::Ident(word) if Word::of(&word) == *name => {
                    out.push(word.span().byte_range())
                }
                _ => {}
            }
        }
    }
    let mut all = Vec::new();
    places(expr.parse().unwrap_or_default(), from, &mut all);
    let mut text = expr.to_string();
    for place in all.into_iter().rev() {
        text.replace_range(place, to);
    }
    text
}

/// Returns `text` with each edit applied. Edits do not overlap and add no lines.
fn apply_edits(text: &str, edits: &Edits) -> String {
    let mut out = String::with_capacity(text.len() * 2);
    let mut done = 0;
    for (&(start, end, _), new) in edits {
        out.push_str(&text[done..start]);
        out.push_str(new);
        done = end;
    }
    out.push_str(&text[done..]);
    out
}

fn split_params_top_level(inner: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut start = 0usize;
    let mut paren = 0usize;
    let mut angle = 0usize;
    for (idx, ch) in inner.char_indices() {
        match ch {
            '(' => paren += 1,
            ')' => paren = paren.saturating_sub(1),
            '<' => angle += 1,
            '>' => angle = angle.saturating_sub(1),
            ',' if paren == 0 && angle == 0 => {
                parts.push(&inner[start..idx]);
                start = idx + 1;
            }
            _ => {}
        }
    }
    parts.push(&inner[start..]);
    parts
}

fn capability_dyn_sig(caps: &[(Effect, bool)], symbols: &Symbols) -> String {
    caps.iter()
        .map(|(effect, is_mut)| capability_param(effect, *is_mut, symbols))
        .filter_map(|param| param.split_once(": ").map(|(_, ty)| ty.to_string()))
        .collect::<Vec<_>>()
        .join(", ")
}

fn augment_params(raw_params: &str, caps: &[(Effect, bool)], symbols: &Symbols) -> String {
    if caps.is_empty() {
        return raw_params.to_string();
    }
    let cap_params: Vec<String> = caps
        .iter()
        .map(|(effect, is_mut)| capability_param(effect, *is_mut, symbols))
        .collect();
    let dyn_sig = capability_dyn_sig(caps, symbols);

    let inner = raw_params
        .strip_prefix('(')
        .and_then(|s| s.strip_suffix(')'))
        .unwrap_or("")
        .trim();

    let rewritten_inner: Vec<String> = split_params_top_level(inner)
        .into_iter()
        .map(str::trim)
        .filter(|p| !p.is_empty())
        .map(|p| augment_fn_trait_bounds(p, &dyn_sig))
        .collect();

    if rewritten_inner.is_empty() {
        format!("({})", cap_params.join(", "))
    } else {
        format!(
            "({}, {})",
            rewritten_inner.join(", "),
            cap_params.join(", ")
        )
    }
}

/// Expand every `Fn(A) -> R`, `FnMut(A) -> R`, or `FnOnce(A) -> R` bound in `text`
/// into `Fn*(A, &dyn Clock, &mut dyn Store) -> R`.
fn augment_fn_trait_bounds(text: &str, dyn_caps: &str) -> String {
    let mut out = String::with_capacity(text.len() + dyn_caps.len());
    let mut cursor = 0usize;
    let bytes = text.as_bytes();
    while cursor < text.len() {
        let next = ["FnMut(", "FnOnce(", "Fn("]
            .iter()
            .filter_map(|kw| {
                let mut search = cursor;
                while let Some(rel) = text[search..].find(kw) {
                    let pos = search + rel;
                    let boundary_ok = pos == 0
                        || !(bytes[pos - 1].is_ascii_alphanumeric() || bytes[pos - 1] == b'_');
                    if boundary_ok {
                        return Some((pos, *kw));
                    }
                    search = pos + 1;
                }
                None
            })
            .min_by_key(|(pos, _)| *pos);

        let Some((pos, kw)) = next else {
            out.push_str(&text[cursor..]);
            break;
        };
        let open_paren = pos + kw.len() - 1;
        let mut depth = 0usize;
        let mut close_paren = None;
        for (j, &b) in bytes.iter().enumerate().skip(open_paren) {
            if b == b'(' {
                depth += 1;
            } else if b == b')' {
                depth -= 1;
                if depth == 0 {
                    close_paren = Some(j);
                    break;
                }
            }
        }
        let Some(close) = close_paren else {
            out.push_str(&text[cursor..]);
            break;
        };
        out.push_str(&text[cursor..=open_paren]);
        let existing = text[open_paren + 1..close].trim();
        if existing.is_empty() {
            out.push_str(dyn_caps);
        } else {
            out.push_str(existing);
            out.push_str(", ");
            out.push_str(dyn_caps);
        }
        out.push(')');
        cursor = close + 1;
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rust_of(source: &str) -> String {
        let program = crate::domain::parser::parse_program(source).unwrap();
        let symbols = Symbols::of(&Configured::of(&program, None));
        let changes = Changes::of(&program, &symbols);
        lower_to_rust(&program, &changes).code
    }

    #[test]
    fn keeps_every_item_of_an_impl_block() {
        let src = "struct B;\nimpl B {\n    pub const MAX: u64 = 3;\n    #[must_use]\n    pub(crate) const fn max(&self) -> u64 with {} { Self::MAX }\n}\n";
        let code = rust_of(src);
        assert!(code.contains("pub const MAX: u64 = 3;"), "{code}");
        assert!(
            code.contains("#[must_use]\npub(crate) const fn max(&self) -> u64 {"),
            "{code}"
        );
    }

    #[test]
    fn keeps_non_ascii_text_when_capabilities_are_injected() {
        let src = r#"
#[effect]
trait Store { fn get(&self) -> u64; }
fn read(s: &str) -> u64 with { Store } { Store::get() }
fn main() with { Console } {
    using Store = M;
    let c = '枝';
    println!("枝 \n枝 🌳 {} {}", c, read("é枝")); // 注釈
}
"#;
        let code = rust_of(src);
        assert!(code.contains("let c = '枝';"), "{code}");
        assert!(
            code.contains(
                r#"println!("枝 \n枝 🌳 {} {}", c, read("é枝", &*__eff_Store)); // 注釈"#
            ),
            "{code}"
        );
    }

    #[test]
    fn a_capability_with_the_name_of_a_built_in_effect_keeps_its_place_among_the_others() {
        let src = r#"
#[effect]
trait Audit { fn note(&mut self); }
#[effect]
trait Clock { fn now(&self) -> u64; }
fn stamp() with { mut Audit, Clock } { Audit::note(); Clock::now(); }
"#;
        let code = rust_of(src);
        assert!(
            code.contains("fn stamp(__eff_Clock: &dyn Clock, __eff_Audit: &mut dyn Audit)"),
            "{code}"
        );
    }
}
