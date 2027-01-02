//! Compares what the inference of types keeps for a call, as [`callees`](crate::domain::callees)
//! finds it, with the function that `rustc` resolves it to, as `rustc --emit=mir` prints it. The
//! form of that text may change with each release, which this test can take because its toolchain
//! is fixed: each probe states the whole list of the calls in its function, so that a change of the
//! form fails it.
//!
//! ```text
//! the program --> rustc --emit=mir --> the calls of each `fn probe_..`  == what the probe states
//!            \--> the inference --> the target kept for the call        == what the probe states
//! ```
//!
//! It also compares the lists of the functions that the types of the standard library have of their
//! own with those that `rustc` finds, and lists where the types of the programs in `examples/`
//! differ between each table of return types and `callees`.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result, anyhow, ensure};
use proc_macro2::Span;
use quote::ToTokens;
use syn::spanned::Spanned;
use syn::visit::{self, Visit};

use crate::domain::callees::{Callees, Known, Target, Targets};
use crate::domain::macros::Configured;
use crate::domain::parser::parse_program;
use crate::domain::std_effects::all_own;
use crate::domain::std_effects::tests::names_with_return_type;
use crate::domain::symbols::{ARRAY, FnId, Home, Placed, SLICE, Source, Symbols, Ty};
use crate::domain::types::{Asking, BodyTypes, Returns, infer_expanded};
use crate::domain::word::joined;

/// A program of plain Rust, which is also one of rsfx. `//@name` marks the line of a declaration.
const PROGRAM: &str = r#"#![allow(unused, unconditional_recursion)]
use std::ops::Deref;

fn free(x: u32) -> u32 { x } //@free

mod m {
    pub fn inside(x: u32) -> u32 { x } //@inside
    pub struct M;
    impl M {
        pub fn go(&self) {} //@go
    }
    pub trait T {
        fn t(&self) {} //@t
    }
    impl T for M {}
}

#[derive(Clone)]
struct Label {
    text: u32,
}

struct Inner;

impl Inner {
    fn tick(&self) -> u32 { 1 } //@tick
    fn make() -> Inner { Inner } //@make
}

trait Tock {
    fn tock(&self) -> u32 { 2 } //@tock
    fn name(&self) -> u32;
}

impl Tock for Inner {
    fn name(&self) -> u32 { 3 } //@name
}

trait Every {
    fn every(&self) -> u32 { 4 } //@every
}

impl<T> Every for T {}

struct Middle(Inner);

impl Deref for Middle {
    type Target = Inner;
    fn deref(&self) -> &Inner { &self.0 }
}

struct Outer(Middle);

impl Deref for Outer {
    type Target = Middle;
    fn deref(&self) -> &Middle { &self.0 }
}

type Alias = Inner;

struct Wide<T>(T);

impl Wide<u8> {
    fn width(&self) -> u32 { 1 }
}

impl Wide<u16> {
    fn width(&self) -> u32 { 2 } //@width16
}

unsafe extern "C" {
    fn abs(x: i32) -> i32;
}

struct Written;

impl Clone for Written {
    fn clone(&self) -> Written { Written }
}

struct Token;

trait Drain {
    fn take(&mut self) -> u32;
}

impl Drain for Option<Token> {
    fn take(&mut self) -> u32 { 0 }
}

type Saved = Result<u32, String>;

trait Build {
    fn build() -> Self;
}

struct Made;

impl Build for Made { fn build() -> Self { Made } } //@build_made

struct Other;

impl Build for Other { fn build() -> Self { Other } }

macro_rules! declare {
    () => {
        #[derive(Clone)]
        struct Generated;
    };
}

struct Mark;

trait ByValue { fn take(self) -> u32; }

impl ByValue for Option<Mark> { fn take(self) -> u32 { 1 } } //@by_value

trait Shared { fn insert(&self) -> u32; }

impl Shared for Option<Mark> { fn insert(&self) -> u32 { 1 } } //@shared

trait Slices { fn as_slice(&self) -> u32; }

impl Slices for Option<Mark> { fn as_slice(&self) -> u32 { 1 } }

trait Picks { fn cloned(self) -> u32; }

impl Picks for Option<Mark> { fn cloned(self) -> u32 { 1 } } //@picks

trait Firsts { fn first(&self) -> u32; }

impl Firsts for Vec<Mark> { fn first(&self) -> u32 { 1 } } //@firsts

trait Clears { fn clear(&mut self) -> u32; }

impl Clears for Vec<Mark> { fn clear(&mut self) -> u32 { 1 } }

trait Trims { fn trim(&self) -> u32; }

impl Trims for String { fn trim(&self) -> u32 { 1 } } //@trims

trait Lens { fn len(&self) -> u32; }

impl Lens for [Mark; 2] { fn len(&self) -> u32 { 1 } } //@lens

struct Case(Label);

impl Deref for Case {
    type Target = Label;
    fn deref(&self) -> &Label { &self.0 }
}

struct Shelf {
    case: Case,
}

trait Second { fn second() -> u32; }

impl Second for Inner { fn second() -> u32 { 2 } } //@second

trait Whole { fn whole(&self) -> u32; }

impl<T> Whole for T { fn whole(&self) -> u32 { 5 } } //@whole

#[derive(Clone)]
struct Vest;

impl Vest {
    fn to_string(&self) -> u32 { 1 }
    fn to_owned(&self) -> u32 { 1 }
}

#[derive(Clone)]
struct Coat(Vest);

impl Deref for Coat {
    type Target = Vest;
    fn deref(&self) -> &Vest { &self.0 }
}

impl std::fmt::Display for Coat {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { Ok(()) }
}

struct Logger;

impl Logger {
    fn level(&self) -> u32 { 1 }
    fn count(&self) -> u32 { 1 }
    fn seal(&self) -> u32 { 1 }
    fn sign(&self) -> u32 { 1 }
    fn stamp(&self) -> u32 { 1 }
    fn near(&self) -> u32 { 1 }
    fn pinned(&self) -> u32 { 1 } //@pinned
    fn hidden(&self) -> u32 { 1 } //@hidden
}

struct Logged(Logger);

impl Deref for Logged {
    type Target = Logger;
    fn deref(&self) -> &Logger { &self.0 }
}

impl Iterator for Logged { type Item = u8; fn next(&mut self) -> Option<u8> { None } } //@next_logged

trait Levels { fn level(&self) -> u8; }

impl<T: Send> Levels for T { fn level(&self) -> u8 { 2 } }

mod sealed {
    pub trait Seals { fn seal(&self) -> u8 { 2 } } //@seals
    pub trait Hides { fn hidden(&self) -> u8 { 2 } }
    impl Hides for super::Logged {}
}

use sealed::Seals as _;

impl sealed::Seals for Logged {}

trait Signs { fn sign(&self) -> u8 { 2 } } //@signs

const _: () = { impl Signs for Logged {} };

trait Stamps { fn stamp(&self) -> u8; }

const _: () = { impl Stamps for Logged { fn stamp(&self) -> u8 { 2 } } };

trait Pins {}

trait Pinned { fn pinned(&self) -> u8; }

impl<T: Pins> Pinned for T { fn pinned(&self) -> u8 { 2 } }

trait Flat { fn flatten(self) -> u32; }

impl Flat for Option<u8> { fn flatten(self) -> u32 { 2 } } //@flat

fn probe_unsure_bound(x: &Logged) { x.level(); }
fn probe_default_of_std(x: Logged) { x.count(); }
fn probe_unnamed_trait(x: &Logged) { x.seal(); }
fn probe_trait_out_of_scope(x: &Logged) { x.hidden(); }
fn probe_default_by_impl_in_const(x: &Logged) { x.sign(); }
fn probe_written_in_const(x: &Logged) { x.stamp(); }
fn probe_impl_at_hand(x: &Logged) {
    trait Near { fn near(&self) -> u8 { 2 } }
    impl Near for Logged {}
    x.near();
}
fn probe_body_unmet_bound() {
    struct Tent { held: Logger }
    impl Deref for Tent {
        type Target = Logger;
        fn deref(&self) -> &Logger { &self.held }
    }
    let x = Tent { held: Logger };
    x.pinned();
}
fn probe_boxed_method(mut x: Box<Logged>) { x.next(); }
fn probe_boxed_path(mut x: Box<Logged>) { Iterator::next(&mut x); }
fn probe_own_for_other_args(x: Option<u8>) { Option::<u8>::flatten(x); }

fn probe_trait_by_value(x: Option<Mark>) { x.take(); }
fn probe_own_by_mut(x: &mut Option<Mark>) { x.take(); }
fn probe_trait_shared(x: &Option<Mark>) { x.insert(); }
fn probe_own_insert(x: &mut Option<Mark>) { x.insert(Mark); }
fn probe_own_path(x: &mut Option<Mark>) { Option::insert(x, Mark); }
fn probe_own_shared(x: &Option<Mark>) { x.as_slice(); }
fn probe_own_of_references(x: Option<Mark>) { x.cloned(); }
fn probe_vec_first(x: &Vec<Mark>) { x.first(); }
fn probe_vec_first_owned(x: Vec<Mark>) { x.first(); }
fn probe_vec_clear(x: &mut Vec<Mark>) { x.clear(); }
fn probe_slice_first(x: &[Mark]) { x.first(); }
fn probe_string_trim(x: &String) { x.trim(); }
fn probe_array_len(x: &[Mark; 2]) { x.len(); }
fn probe_copied_reference() {
    #[derive(Clone)]
    struct Seed;
    struct Pod { seed: Seed }
    impl Deref for Pod {
        type Target = Seed;
        fn deref(&self) -> &Seed { &self.seed }
    }
    let x = Pod { seed: Seed };
    let y = &x;
    y.clone();
}
fn probe_copied_reference_of_module(x: &Case) { x.clone(); }
fn probe_derived_behind(x: Case) { x.clone(); }
fn probe_derived_behind_field(x: &Shelf) { x.case.clone(); }
fn probe_clone_path_of_reference(x: &Mark) { Clone::clone(&x); }
fn probe_glob_variant() {
    use std::collections::*;
    Some(Mark);
}
fn probe_glob_type() {
    use std::collections::*;
    VecDeque::<u8>::new();
}
fn probe_second_bound<T: Tock + Second>() { T::second(); }
fn probe_blanket_path(x: &Inner) { Every::every(x); }
fn probe_blanket_qualified(x: &Inner) { <Inner as Whole>::whole(x); }
fn probe_shown(x: &Coat) { x.to_string(); }
fn probe_shown_in_body() {
    struct Robe { vest: Vest }
    impl Deref for Robe {
        type Target = Vest;
        fn deref(&self) -> &Vest { &self.vest }
    }
    impl std::fmt::Display for Robe {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { Ok(()) }
    }
    let x = Robe { vest: Vest };
    x.to_string();
}
fn probe_to_owned(x: &Coat) { x.to_owned(); }

fn probe_std_clone(x: Option<&String>) { x.map(Clone::clone); }
fn probe_own_method(x: &mut Option<Token>) { x.take(); }
fn probe_body_derived() {
    #[derive(Clone)]
    struct Twin;
    let x = Twin;
    x.clone();
}
fn probe_body_derived_behind() {
    #[derive(Clone)]
    struct Held;
    struct Holder { held: Held }
    impl Deref for Holder {
        type Target = Held;
        fn deref(&self) -> &Held { &self.held }
    }
    let x = Holder { held: Held };
    x.clone();
}
fn probe_macro_type() {
    declare!();
    let x = Generated;
    x.clone();
}
fn probe_alias_std(x: Saved) { Saved::ok(x); }
fn probe_annotated() { let x: Made = Build::build(); }

fn probe_free() { free(1); }
fn probe_module() { m::inside(1); }
fn probe_in_module(x: &m::M) { x.go(); }
fn probe_in_module_default(x: &m::M) { use m::T; x.t(); }
fn probe_method(x: &Inner) { x.tick(); }
fn probe_type_path(x: &Inner) { Inner::tick(x); }
fn probe_associated() { Inner::make(); }
fn probe_alias(x: &Alias) { Alias::tick(x); }
fn probe_default(x: &Inner) { x.tock(); }
fn probe_default_path(x: &Inner) { Inner::tock(x); }
fn probe_written(x: &Inner) { x.name(); }
fn probe_trait_path(x: &Inner) { Tock::name(x); }
fn probe_qualified(x: &Inner) { <Inner as Tock>::name(x); }
fn probe_trait_default(x: &Inner) { Tock::tock(x); }
fn probe_blanket(x: &Inner) { x.every(); }
fn probe_one_deref(x: &Middle) { x.tick(); }
fn probe_two_derefs(x: &Outer) { x.tick(); }
fn probe_narrowed(x: &Wide<u16>) { x.width(); }
fn probe_bound<T: Tock>(x: &T) { x.name(); }
fn probe_derived(x: &Label) { x.clone(); }
fn probe_clone_path(x: &Label) { Clone::clone(x); }
fn probe_passed(x: Option<u32>) { x.map(free); }
fn probe_passed_clone(x: Option<&Label>) { x.map(Clone::clone); }
fn probe_std(x: Result<u32, u32>) { Result::ok(x); }
fn probe_extern() { unsafe { abs(1) }; }
fn probe_body() {
    fn within() -> u32 { 1 }
    within();
}
fn probe_body_type() {
    struct Here;
    impl Here {
        fn here(&self) -> u32 { 1 }
    }
    Here.here();
}

fn to_vec(x: u32) -> u32 { x }

struct Hand;

trait Makes { fn make(&self) -> u32; }

impl Makes for &Hand { fn make(&self) -> u32 { 1 } } //@make_of_reference

#[derive(Clone, Copy)]
struct Pair;

impl Pair { fn clone(&self) -> u32 { 1 } }

struct Kept { it: Pair }

fn probe_slice_to_vec(x: &[u8]) { <[u8]>::to_vec(x); }
fn probe_through_reference(h: &Hand) { <&Hand>::make(&h); }
fn probe_clone_of_two_references(x: &&Vec<u8>) { Clone::clone(x); }
fn probe_self_by_result(x: &Box<Label>) { let y: Label = Clone::clone(x); }
fn probe_clone_of_field(x: &Kept) { Clone::clone(&x.it); }

fn main() {}
"#;

/// What rsfx is to find.
#[derive(Debug, Clone, Copy, PartialEq)]
enum Expect {
    /// The one function declared on the line with this mark.
    Decl(&'static str),
    Derived(&'static str),
    Outside(&'static str),
    OfBody,
    Foreign,
    /// That it is not known: the function that `rustc` calls is not one that rsfx can tell.
    Unknown,
    /// An answer that is not certain.
    NotCertain,
}

struct Probe {
    name: &'static str,
    /// The calls that the MIR of the function has, with each function that is passed on to one.
    mir: &'static [&'static str],
    /// Whether the function that is asked about is the one passed on to the call.
    is_passed: bool,
    /// Whether it is asked about as `#[no_alloc]` asks ([`Asking::for_no_alloc`]).
    only_certain: bool,
    rsfx: Expect,
}

const fn call(name: &'static str, mir: &'static [&'static str], rsfx: Expect) -> Probe {
    Probe {
        name,
        mir,
        is_passed: false,
        only_certain: false,
        rsfx,
    }
}

/// A [`call`] that is asked about as `#[no_alloc]` asks.
const fn certain(name: &'static str, mir: &'static [&'static str], rsfx: Expect) -> Probe {
    Probe {
        only_certain: true,
        ..call(name, mir, rsfx)
    }
}

const fn passed(name: &'static str, mir: &'static [&'static str], rsfx: Expect) -> Probe {
    Probe {
        name,
        mir,
        is_passed: true,
        only_certain: false,
        rsfx,
    }
}

const PROBES: &[Probe] = &[
    call("probe_free", &["free"], Expect::Decl("free")),
    call("probe_module", &["inside"], Expect::Decl("inside")),
    call("probe_in_module", &["M::go"], Expect::Decl("go")),
    call(
        "probe_in_module_default",
        &["<M as T>::t"],
        Expect::Decl("t"),
    ),
    call("probe_method", &["Inner::tick"], Expect::Decl("tick")),
    call("probe_type_path", &["Inner::tick"], Expect::Decl("tick")),
    call("probe_associated", &["Inner::make"], Expect::Decl("make")),
    call("probe_alias", &["Inner::tick"], Expect::Decl("tick")),
    call(
        "probe_default",
        &["<Inner as Tock>::tock"],
        Expect::Decl("tock"),
    ),
    call(
        "probe_default_path",
        &["<Inner as Tock>::tock"],
        Expect::Decl("tock"),
    ),
    call(
        "probe_written",
        &["<Inner as Tock>::name"],
        Expect::Decl("name"),
    ),
    call(
        "probe_trait_path",
        &["<Inner as Tock>::name"],
        Expect::Decl("name"),
    ),
    call(
        "probe_qualified",
        &["<Inner as Tock>::name"],
        Expect::Decl("name"),
    ),
    call(
        "probe_trait_default",
        &["<Inner as Tock>::tock"],
        Expect::Decl("tock"),
    ),
    call(
        "probe_blanket",
        &["<Inner as Every>::every"],
        Expect::Decl("every"),
    ),
    call(
        "probe_one_deref",
        &["<Middle as Deref>::deref", "Inner::tick"],
        Expect::Decl("tick"),
    ),
    call(
        "probe_two_derefs",
        &[
            "<Outer as Deref>::deref",
            "<Middle as Deref>::deref",
            "Inner::tick",
        ],
        Expect::Decl("tick"),
    ),
    call(
        "probe_narrowed",
        &["Wide::<u16>::width"],
        Expect::Decl("width16"),
    ),
    call("probe_bound", &["<T as Tock>::name"], Expect::Decl("name")),
    call(
        "probe_derived",
        &["<Label as Clone>::clone"],
        Expect::Derived("Label"),
    ),
    call(
        "probe_clone_path",
        &["<Label as Clone>::clone"],
        Expect::Derived("Label"),
    ),
    passed(
        "probe_passed",
        &[
            "Option::<u32>::map::<u32, fn(u32) -> u32 {free}>",
            "passed free",
        ],
        Expect::Decl("free"),
    ),
    passed(
        "probe_passed_clone",
        &[
            "Option::<&Label>::map::<Label, for<'a> fn(&'a Label) -> Label {<Label as Clone>::clone}>",
            "passed <Label as Clone>::clone",
        ],
        Expect::Derived("Label"),
    ),
    call(
        "probe_std",
        &["Result::<u32, u32>::ok"],
        Expect::Outside("Result::ok"),
    ),
    call("probe_extern", &["abs"], Expect::Foreign),
    call("probe_body", &["within"], Expect::OfBody),
    call("probe_body_type", &["Here::here"], Expect::OfBody),
    passed(
        "probe_std_clone",
        &[
            "Option::<&String>::map::<String, for<'a> fn(&'a String) -> String {<String as Clone>::clone}>",
            "passed <String as Clone>::clone",
        ],
        Expect::Outside("Clone::clone"),
    ),
    call(
        "probe_own_method",
        &["Option::<Token>::take"],
        Expect::Outside("Option::take"),
    ),
    call(
        "probe_body_derived",
        &["<Twin as Clone>::clone"],
        Expect::Derived("Twin"),
    ),
    call(
        "probe_body_derived_behind",
        &["<Holder as Deref>::deref", "<Held as Clone>::clone"],
        Expect::Derived("Held"),
    ),
    call(
        "probe_macro_type",
        &["<Generated as Clone>::clone"],
        Expect::Derived("Generated"),
    ),
    call(
        "probe_alias_std",
        &["Result::<u32, String>::ok"],
        Expect::Outside("Result::ok"),
    ),
    call(
        "probe_annotated",
        &["<Made as Build>::build"],
        Expect::Decl("build_made"),
    ),
    // A method of a trait and one that the type of the standard library has of its own.
    call(
        "probe_trait_by_value",
        &["<Option<Mark> as ByValue>::take"],
        Expect::Decl("by_value"),
    ),
    call(
        "probe_own_by_mut",
        &["Option::<Mark>::take"],
        Expect::Outside("Option::take"),
    ),
    call(
        "probe_trait_shared",
        &["<Option<Mark> as Shared>::insert"],
        Expect::Decl("shared"),
    ),
    call(
        "probe_own_insert",
        &["Option::<Mark>::insert"],
        Expect::Outside("Option::insert"),
    ),
    call(
        "probe_own_path",
        &["Option::<Mark>::insert"],
        Expect::Outside("Option::insert"),
    ),
    call(
        "probe_own_shared",
        &["Option::<Mark>::as_slice"],
        Expect::Outside("Option::as_slice"),
    ),
    call(
        "probe_own_of_references",
        &["<Option<Mark> as Picks>::cloned"],
        Expect::Decl("picks"),
    ),
    call(
        "probe_vec_first",
        &["<Vec<Mark> as Firsts>::first"],
        Expect::Decl("firsts"),
    ),
    call(
        "probe_vec_first_owned",
        &["<Vec<Mark> as Firsts>::first"],
        Expect::Decl("firsts"),
    ),
    call(
        "probe_vec_clear",
        &["Vec::<Mark>::clear"],
        Expect::Outside("Vec::clear"),
    ),
    call(
        "probe_slice_first",
        &["core::slice::<impl [Mark]>::first"],
        Expect::Outside("[]::first"),
    ),
    call(
        "probe_string_trim",
        &["<String as Trims>::trim"],
        Expect::Decl("trims"),
    ),
    call(
        "probe_array_len",
        &["<[Mark; 2] as Lens>::len"],
        Expect::Decl("lens"),
    ),
    // The MIR of a copy of a reference has no call.
    call(
        "probe_copied_reference",
        &[],
        Expect::Outside("Clone::clone"),
    ),
    call(
        "probe_copied_reference_of_module",
        &[],
        Expect::Outside("Clone::clone"),
    ),
    call(
        "probe_derived_behind",
        &["<Case as Deref>::deref", "<Label as Clone>::clone"],
        Expect::Derived("Label"),
    ),
    call(
        "probe_derived_behind_field",
        &["<Case as Deref>::deref", "<Label as Clone>::clone"],
        Expect::Derived("Label"),
    ),
    call(
        "probe_clone_path_of_reference",
        &[],
        Expect::Outside("Clone::clone"),
    ),
    call("probe_glob_variant", &[], Expect::Outside("Some")),
    call(
        "probe_glob_type",
        &["std::collections::VecDeque::<u8>::new"],
        Expect::Outside("VecDeque::new"),
    ),
    call(
        "probe_second_bound",
        &["<T as Second>::second"],
        Expect::Decl("second"),
    ),
    call(
        "probe_blanket_path",
        &["<Inner as Every>::every"],
        Expect::Decl("every"),
    ),
    call(
        "probe_blanket_qualified",
        &["<Inner as Whole>::whole"],
        Expect::Decl("whole"),
    ),
    call(
        "probe_shown",
        &["<Coat as ToString>::to_string"],
        Expect::Outside("ToString::to_string"),
    ),
    call(
        "probe_shown_in_body",
        &["<Robe as ToString>::to_string"],
        Expect::Outside("ToString::to_string"),
    ),
    call(
        "probe_to_owned",
        &["<Coat as ToOwned>::to_owned"],
        Expect::Outside("ToOwned::to_owned"),
    ),
    // A type that dereferences to one with a method of the name has the method of a trait, too.
    call(
        "probe_unsure_bound",
        &["<Logged as Levels>::level"],
        Expect::Unknown,
    ),
    call(
        "probe_default_of_std",
        &["<Logged as Iterator>::count"],
        Expect::Outside("Iterator::count"),
    ),
    call(
        "probe_unnamed_trait",
        &["<Logged as Seals>::seal"],
        Expect::Decl("seals"),
    ),
    call(
        "probe_trait_out_of_scope",
        &["<Logged as Deref>::deref", "Logger::hidden"],
        Expect::Decl("hidden"),
    ),
    call(
        "probe_default_by_impl_in_const",
        &["<Logged as Signs>::sign"],
        Expect::Decl("signs"),
    ),
    call(
        "probe_written_in_const",
        &["<Logged as Stamps>::stamp"],
        Expect::Unknown,
    ),
    call(
        "probe_impl_at_hand",
        &["<Logged as Near>::near"],
        Expect::OfBody,
    ),
    call(
        "probe_body_unmet_bound",
        &["<Tent as Deref>::deref", "Logger::pinned"],
        Expect::Decl("pinned"),
    ),
    // That of the `Box` calls the one of what it holds.
    call(
        "probe_boxed_method",
        &["<Box<Logged> as Iterator>::next"],
        Expect::Decl("next_logged"),
    ),
    call(
        "probe_boxed_path",
        &["<Box<Logged> as Iterator>::next"],
        Expect::Decl("next_logged"),
    ),
    call(
        "probe_own_for_other_args",
        &["<Option<u8> as Flat>::flatten"],
        Expect::Decl("flat"),
    ),
    // A path through a type without a name, or through a reference.
    call(
        "probe_slice_to_vec",
        &["slice::<impl [u8]>::to_vec"],
        Expect::Outside("_::to_vec"),
    ),
    call(
        "probe_through_reference",
        &["<&Hand as Makes>::make"],
        Expect::Decl("make_of_reference"),
    ),
    // `Self` is the reference, which is copied.
    certain("probe_clone_of_two_references", &[], Expect::NotCertain),
    certain(
        "probe_self_by_result",
        &["<Label as Clone>::clone"],
        Expect::Derived("Label"),
    ),
    // The derived `Clone`, and not the function that the type has by itself.
    call(
        "probe_clone_of_field",
        &["<Pair as Clone>::clone"],
        Expect::Derived("Pair"),
    ),
];

/// The calls in each `fn probe_..` of a MIR text, in order: the callee, and after it each argument
/// that is a function.
fn calls_of(mir: &str) -> BTreeMap<String, Vec<String>> {
    let mut all = BTreeMap::new();
    let mut current: Option<String> = None;
    for line in mir.lines() {
        if let Some(rest) = line.strip_prefix("fn ") {
            let name = rest.split('(').next().unwrap_or_default();
            let is_probe = name.starts_with("probe_") && !name.contains("::");
            current = is_probe.then(|| name.to_string());
            if let Some(name) = &current {
                all.insert(name.clone(), Vec::new());
            }
            continue;
        }
        let Some(calls) = current.as_ref().and_then(|name| all.get_mut(name)) else {
            continue;
        };
        let Some((call, _)) = line.split_once(" -> [return: ") else {
            continue;
        };
        let Some((_, call)) = call.split_once(" = ") else {
            continue;
        };
        let Some(open) = opening_paren(call) else {
            continue;
        };
        calls.push(call[..open].to_string());
        let args = &call[open + 1..call.len() - 1];
        let is_value = |arg: &&str| {
            ["copy ", "move ", "const "]
                .iter()
                .any(|kind| arg.starts_with(kind))
        };
        let functions = args
            .split(", ")
            .filter(|arg| !arg.is_empty() && !is_value(arg));
        calls.extend(functions.map(|arg| format!("passed {arg}")));
    }
    all
}

/// The `(` that the `)` at the end of the text closes.
fn opening_paren(call: &str) -> Option<usize> {
    let mut depth = 0usize;
    for (at, ch) in call.char_indices().rev() {
        match ch {
            ')' => depth += 1,
            '(' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some(at);
                }
            }
            _ => {}
        }
    }
    None
}

fn output_dir(test: &str) -> Result<PathBuf> {
    let exe = std::env::current_exe().context("the path of the test binary")?;
    let dir = exe.parent().context("its directory")?;
    let dir = dir.join("callee-oracle").join(test);
    std::fs::create_dir_all(&dir).context("the output directory")?;
    Ok(dir)
}

/// The `rustc` of the toolchain of this repository.
fn rustc() -> Command {
    let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_string());
    let mut command = Command::new(rustc);
    command.current_dir(env!("CARGO_MANIFEST_DIR"));
    command
}

fn mir_of(program: &str, test: &str) -> Result<String> {
    let dir = output_dir(test)?;
    let source = dir.join("probe.rs");
    let mir = dir.join("probe.mir");
    std::fs::write(&source, program).context("the source file")?;
    let done = rustc()
        .args([
            "--emit=mir",
            "--edition",
            "2024",
            "--crate-name",
            "probe",
            "-o",
        ])
        .arg(&mir)
        .arg(&source)
        .output()
        .context("rustc runs")?;
    let errors = String::from_utf8_lossy(&done.stderr);
    ensure!(done.status.success(), "{errors}");
    std::fs::read_to_string(&mir).context("the MIR")
}

/// The first call in a function body, outside the items that it declares.
#[derive(Default)]
struct FirstCall<'t>(Option<&'t syn::Expr>);

impl<'t> Visit<'t> for FirstCall<'t> {
    fn visit_item(&mut self, _: &'t syn::Item) {}

    fn visit_expr(&mut self, expr: &'t syn::Expr) {
        match expr {
            syn::Expr::Call(_) | syn::Expr::MethodCall(_) => {
                self.0.get_or_insert(expr);
            }
            _ => visit::visit_expr(self, expr),
        }
    }
}

/// The position of the name that the path of an expression calls.
fn name_at(expr: &syn::Expr) -> Result<usize> {
    let syn::Expr::Path(path) = expr else {
        return Err(anyhow!("a path is called or passed on"));
    };
    let last = path.path.segments.last().context("a name in the path")?;
    Ok(last.ident.span().byte_range().start)
}

struct Program {
    symbols: Symbols,
}

impl Program {
    fn of(source: &str) -> Result<(Self, crate::domain::ast::Program)> {
        let parsed = parse_program(source).map_err(|error| anyhow!("{error:?}"))?;
        let configured = Configured::of(&parsed, None);
        let symbols = Symbols::of(&configured);
        let expanded = (*configured.expanded).clone();
        Ok((Self { symbols }, expanded))
    }

    /// The targets that the inference keeps for `placed`, and the position of the call that the
    /// probe is about.
    fn target(
        &self,
        expanded: &crate::domain::ast::Program,
        placed: &Placed<'_>,
        probe: &Probe,
    ) -> Result<(Targets, usize)> {
        let symbols = &self.symbols;
        let code = symbols.expanded_body(placed).context("the body parses")?;
        let callees = Callees::new(expanded, symbols);
        let asking = match probe.only_certain {
            true => Asking::for_no_alloc(&callees),
            false => Asking::new(&callees, Known::All),
        };
        let returns = Returns::Callees(asking);
        let types: BodyTypes = infer_expanded(&code, placed, symbols, returns);
        let mut first = FirstCall::default();
        first.visit_block(&code.body.block);
        let at = match first.0.context("a call in the probe")? {
            syn::Expr::Call(call) => name_at(&call.func)?,
            syn::Expr::MethodCall(call) if probe.is_passed => {
                let passed = call.args.first();
                name_at(passed.context("the function that is passed on")?)?
            }
            syn::Expr::MethodCall(call) => call.method.span().byte_range().start,
            _ => return Err(anyhow!("only calls are collected")),
        };
        let targets = types.targets.context("the targets are kept")?;
        Ok((targets, at))
    }
}

fn line_of(mark: &str) -> Result<usize> {
    let mark = format!("//@{mark}");
    let mut lines = PROGRAM.lines();
    let at = lines.position(|line| line.ends_with(&mark));
    Ok(at.context("the mark is in the program")? + 1)
}

#[test]
fn each_call_leads_where_rustc_resolves_it_to() -> Result<()> {
    let calls = calls_of(&mir_of(PROGRAM, "each_call")?);
    assert_eq!(calls.len(), PROBES.len(), "the probe functions in the MIR");
    let (program, expanded) = Program::of(PROGRAM)?;
    let (code, unreadable) = program.symbols.code_of(&expanded);
    assert!(unreadable.is_empty(), "{unreadable:?}");
    let code: Vec<Placed<'_>> = code.into_iter().filter(|placed| !placed.nameless).collect();
    // The functions with code are the first of the list, in the same order.
    let position = |id: FnId| {
        let mut all = program.symbols.sigs();
        all.position(|(one, _)| one == id).context("in the list")
    };
    let mut wrong = Vec::new();
    for probe in PROBES {
        let mir = calls.get(probe.name).context("the probe is in the MIR")?;
        assert_eq!(mir, probe.mir, "the calls of `{}`", probe.name);
        let placed = code
            .iter()
            .find(|placed| placed.func.name.written() == probe.name)
            .context("rsfx has the probe")?;
        let (targets, at) = program.target(&expanded, placed, probe)?;
        let target = targets.at(at).with_context(|| {
            let name = probe.name;
            format!("the call of `{name}` was read")
        })?;
        let holds = match (target, probe.rsfx) {
            (Target::Functions { all, .. }, Expect::Decl(mark)) => match all.as_slice() {
                [one] => {
                    let sig = program.symbols.sig(*one);
                    sig.source == Source::Code
                        && code[position(*one)?].func.span.line == line_of(mark)?
                }
                _ => false,
            },
            (Target::Functions { all, .. }, Expect::Foreign) => match all.as_slice() {
                [one] => program.symbols.sig(*one).source == Source::Foreign,
                _ => false,
            },
            (Target::DerivedClone(ty), Expect::Derived(name)) => declared_name(ty) == name,
            (Target::Outside { path, .. }, Expect::Outside(expected)) => joined(path) == expected,
            (Target::OfBody { .. }, Expect::OfBody)
            | (Target::Unknown(_) | Target::MayHave { .. }, Expect::Unknown) => true,
            (target, Expect::NotCertain) => !target.is_certain(),
            _ => false,
        };
        if !holds {
            wrong.push(format!(
                "{}: expected {:?}, found {target:?}",
                probe.name, probe.rsfx
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    Ok(())
}

/// The lines of a program where `rustc` finds that a type has no function of the name of a path that
/// can be called: there is none, it is private, or it is not stable.
fn lines_without_function(program: &str, test: &str) -> Result<BTreeSet<usize>> {
    let dir = output_dir(test)?;
    let source = dir.join("paths.rs");
    std::fs::write(&source, program).context("the source file")?;
    let done = rustc()
        .args([
            "--emit=metadata",
            "--error-format=short",
            "--edition",
            "2024",
            "--crate-name",
            "paths",
            "-o",
        ])
        .arg(dir.join("paths.rmeta"))
        .arg(&source)
        .output()
        .context("rustc runs")?;
    let errors = String::from_utf8_lossy(&done.stderr);
    // `<file>:<line>:<column>: error[<code>]: ..`
    let places = errors.lines().filter_map(|line| {
        let (_, place) = line.split_once("paths.rs:")?;
        let mut parts = place.splitn(3, ':');
        let (line, _, message) = (parts.next()?, parts.next()?, parts.next()?);
        let codes = ["error[E0599]", "error[E0624]", "error[E0658]"];
        let is_absent = codes.iter().any(|code| message.trim().starts_with(code));
        line.parse().ok().filter(|_| is_absent)
    });
    Ok(places.collect())
}

/// The lists of the functions that the types of the standard library have of their own, against
/// `rustc`. Each name of a list, and each method that the inference has a return type for, is asked
/// for on each of the types, so a name that is missing from the list of one type is found.
#[test]
fn a_type_has_the_functions_of_its_own_that_rustc_finds() -> Result<()> {
    let own = all_own();
    let mut names: BTreeSet<&str> = names_with_return_type().into_iter().collect();
    names.extend(own.iter().flat_map(|(_, names)| names.iter().copied()));
    // The line of each path is its place in the list.
    let head = "#![allow(unused, deprecated)] use std::collections::*; fn main() {}";
    let mut program = head.to_string();
    let mut asked = vec![None];
    for (of, listed) in &own {
        let ty = match *of {
            SLICE => "[_]".to_string(),
            ARRAY => "[_; 1]".to_string(),
            "str" | "String" => of.to_string(),
            "Result" | "HashMap" | "BTreeMap" => format!("{of}<_, _>"),
            _ => format!("{of}<_>"),
        };
        for name in &names {
            // `AsRef` and `AsMut` are in scope, and other types have them.
            let is_of_trait = matches!(*name, "as_ref" | "as_mut");
            if is_of_trait && !matches!(*of, "Option" | "Result") {
                continue;
            }
            // Not stable, which `rustc` does not say where the type of the elements is inferred.
            if matches!((*of, *name), (SLICE, "as_bytes") | (ARRAY, "transpose")) {
                continue;
            }
            program.push_str(&format!(
                "\nfn path_{}() {{ let _ = <{ty}>::{name}; }}",
                asked.len()
            ));
            asked.push(Some((*of, *name, listed.contains(name))));
        }
    }
    let absent = lines_without_function(&program, "own_functions")?;
    ensure!(!absent.is_empty(), "rustc finds no error");
    let mut wrong = Vec::new();
    for (at, asked) in asked.into_iter().enumerate() {
        let Some((of, name, is_listed)) = asked else {
            continue;
        };
        let is_there = !absent.contains(&(at + 1));
        if is_listed != is_there {
            wrong.push(format!(
                "`{of}::{name}`: listed {is_listed}, rustc {is_there}"
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    Ok(())
}

/// The name that a type is declared with, also for one of a body.
fn declared_name(ty: &Ty) -> &str {
    match &ty.home {
        Home::Body { name, .. } => name.key(),
        _ => ty.name.key(),
    }
}

/// A type as the list of differences shows it.
fn shown(ty: Option<&Ty>) -> String {
    let Some(ty) = ty else {
        return "?".to_string();
    };
    let reference = if ty.by_ref { "&" } else { "" };
    let args: Vec<String> = ty.args.iter().map(|arg| shown(Some(arg))).collect();
    let args = match args.is_empty() {
        true => String::new(),
        false => format!("<{}>", args.join(", ")),
    };
    format!("{reference}{}{args}", declared_name(ty))
}

/// The expressions of a body, each before its parts.
#[derive(Default)]
struct Expressions<'t>(Vec<&'t syn::Expr>);

impl<'t> Visit<'t> for Expressions<'t> {
    fn visit_expr(&mut self, expr: &'t syn::Expr) {
        self.0.push(expr);
        visit::visit_expr(self, expr);
    }
}

fn programs_in(directory: &Path, all: &mut Vec<PathBuf>) -> Result<()> {
    for entry in std::fs::read_dir(directory).context("the directory of the examples")? {
        let path = entry.context("an entry of the examples")?.path();
        if path.is_dir() {
            programs_in(&path, all)?;
        } else if path
            .extension()
            .is_some_and(|extension| extension == "rsfx")
        {
            all.push(path);
        }
    }
    Ok(())
}

/// Where the types of the expressions, and of the receivers of the method calls, of one program
/// differ: a line for each and for each two ways to infer them. The table of `symbols`, which the
/// check of effects asks, is compared with what `callees` tells, with what it tells where
/// `#[no_alloc]` asks it, and with what it tells as [`Known::AsBefore`].
///
/// The types of patterns, and those in the text of a macro call that stays in the body, are not
/// compared.
fn differences(name: &str, source: &str) -> Result<Vec<String>> {
    let (program, expanded) = Program::of(source)?;
    let symbols = &program.symbols;
    let callees = Callees::new(&expanded, symbols);
    let (code, _) = symbols.code_of(&expanded);
    let mut all = Vec::new();
    for placed in &code {
        let Some(body) = symbols.expanded_body(placed) else {
            continue;
        };
        let infer =
            |asking: Asking<'_>| infer_expanded(&body, placed, symbols, Returns::Callees(asking));
        let known = infer(Asking::new(&callees, Known::All));
        let certain = infer(Asking::for_no_alloc(&callees));
        let as_before = infer(Asking::new(&callees, Known::AsBefore));
        let of_symbols = infer_expanded(&body, placed, symbols, symbols);
        let compared = [
            (("symbols", &of_symbols), ("callees", &known)),
            (("symbols", &of_symbols), ("callees only certain", &certain)),
            (("symbols", &of_symbols), ("callees as before", &as_before)),
        ];
        let function = placed.func.name.written();
        let mut expressions = Expressions::default();
        expressions.visit_block(&body.body.block);
        for ((table, before), (asked, after)) in compared {
            let mut compare =
                |span: Span, what: &dyn Fn() -> String, old: Option<&Ty>, new: Option<&Ty>| {
                    if old != new {
                        let (line, what) = (span.start().line, what());
                        let (old, new) = (shown(old), shown(new));
                        all.push(format!(
                            "{name} `{function}` {line}: {what}: {table} {old}, {asked} {new}"
                        ));
                    }
                };
            for expr in &expressions.0 {
                let text = || format!("`{}`", expr.to_token_stream());
                compare(expr.span(), &text, before.expr(expr), after.expr(expr));
                if let syn::Expr::MethodCall(call) = expr {
                    let method = &call.method;
                    let at = method.span().byte_range().start;
                    let (old, new) = (before.receivers.get(&at), after.receivers.get(&at));
                    let text = || format!("the receiver of `{method}`");
                    compare(method.span(), &text, old, new);
                }
            }
        }
    }
    Ok(all)
}

/// The differences that a switch of a rule to `callees` would meet in the examples. A difference
/// that is added or goes fails the test, so that it is judged.
#[test]
fn the_examples_differ_from_each_table_where_listed() -> Result<()> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples");
    let mut programs = Vec::new();
    programs_in(&root, &mut programs)?;
    programs.sort();
    ensure!(!programs.is_empty(), "there are examples");
    let mut all = Vec::new();
    for path in programs {
        let source = std::fs::read_to_string(&path).context("an example")?;
        let name = path.strip_prefix(&root).context("under the examples")?;
        all.extend(differences(&name.display().to_string(), &source)?);
    }
    insta::assert_snapshot!(all.join("\n"), @"");
    Ok(())
}

/// The comparison sees a difference: a default method gives a type with `callees` only.
#[test]
fn a_type_that_only_callees_gives_is_a_difference() -> Result<()> {
    let source = "trait Tr { fn make(&self) -> u8 { 1 } } struct A; impl Tr for A {} \
                  fn probe(a: &A) { a.make(); }";
    let all = differences("one", source)?;
    insta::assert_snapshot!(all.join("\n"), @r"
    one `probe` 1: `a . make ()`: symbols ?, callees u8
    one `probe` 1: `a . make ()`: symbols ?, callees only certain u8
    ");
    Ok(())
}

/// It sees one of a receiver, and one that is there as before: no table gives a type for a method
/// that the program gives a type of the standard library.
#[test]
fn a_receiver_that_only_callees_knows_is_a_difference() -> Result<()> {
    let source = "struct Token; trait Tr { fn made(&self) -> u8; } \
                  impl Tr for Option<Token> { fn made(&self) -> u8 { 1 } } \
                  fn probe(x: &Option<Token>) { x.made().seen(); }";
    let all = differences("two", source)?;
    insta::assert_snapshot!(all.join("\n"), @r"
    two `probe` 1: the receiver of `seen`: symbols ?, callees u8
    two `probe` 1: `x . made ()`: symbols ?, callees u8
    two `probe` 1: the receiver of `seen`: symbols ?, callees only certain u8
    two `probe` 1: `x . made ()`: symbols ?, callees only certain u8
    two `probe` 1: the receiver of `seen`: symbols ?, callees as before u8
    two `probe` 1: `x . made ()`: symbols ?, callees as before u8
    ");
    Ok(())
}

/// Programs with the forms of a call of which a table gives the type, or that of a value that it is
/// joined with, and `callees` has to find another function than the table, or none.
const FORMS: &[(&str, &str)] = &[
    (
        "default",
        "enum Kind { A } trait State: Sized { fn same(self) -> Self { self } } \
         impl State for Kind {} \
         fn probe(c: bool, k: Kind) { if c { k.same() } else { k }; }",
    ),
    (
        "any",
        "enum Kind { A } trait Same: Sized { fn same(self) -> Self; } \
         impl<T> Same for T { fn same(self) -> T { self } } \
         fn probe(c: bool, k: Kind) { if c { k.same() } else { k }; }",
    ),
    (
        "associated",
        "enum Kind { A } struct X; trait Out { type Out; fn made(&self) -> Self::Out { loop {} } } \
         impl Out for X { type Out = Kind; } \
         fn probe(c: bool, x: X, k: Kind) { if c { x.made() } else { k }; }",
    ),
    (
        "parameter",
        "enum Kind { A } struct X; trait Gives<K> { fn given(&self) -> K { loop {} } } \
         impl Gives<Kind> for X {} \
         fn probe(c: bool, x: X, k: Kind) { if c { x.given() } else { k }; }",
    ),
    (
        "bound",
        "trait State: Sized { fn same(self) -> Self { self } } \
         fn probe<T: State>(x: T) { x.same(); }",
    ),
    (
        "unknown",
        "trait State: Sized { fn same(self) -> Self { self } } \
         fn probe() { State::same(lost()); }",
    ),
    (
        "variant",
        "enum Kind { A } enum Ev { Ok(Kind), No } use Ev::*; \
         fn probe(k: Kind) { let x = Ok(k); match x { Ok(t) => t, _ => Kind::A }; }",
    ),
    (
        "pointer",
        "enum Kind { A } struct Lexer; \
         impl Iterator for Lexer { type Item = Kind; fn next(&mut self) -> Option<Kind> { None } } \
         fn probe(mut b: Box<Lexer>) { b.next(); Iterator::next(&mut b); }",
    ),
    (
        "iterator",
        "enum Kind { A } struct Lexer; \
         impl Iterator for Lexer { type Item = Kind; fn next(&mut self) -> Option<Kind> { None } } \
         fn probe(mut it: impl Iterator<Item = char>) { it.next(); }",
    ),
    (
        "arguments",
        "enum Kind { A } trait Flat { fn flatten(self) -> Kind; } \
         impl Flat for Option<u8> { fn flatten(self) -> Kind { Kind::A } } \
         fn probe(x: Option<u8>) { Option::<u8>::flatten(x); }",
    ),
    (
        "deref",
        "struct In; impl In { fn code(&self) -> u8 { 1 } fn tick(&self) -> u8 { 1 } } \
         struct Out(In); \
         impl std::ops::Deref for Out { type Target = In; fn deref(&self) -> &In { &self.0 } } \
         trait Code { fn code(&self) -> u16; } \
         impl<T: Send> Code for T { fn code(&self) -> u16 { 1 } } \
         fn probe(x: Out) { x.code(); x.tick(); }",
    ),
];

/// A rule that asks `callees` in the place of a table loses no type: where the two differ,
/// `callees` gives a type. That is so for what `#[no_alloc]` asks it, too.
#[test]
fn no_type_of_a_table_is_lost() -> Result<()> {
    let mut all = Vec::new();
    for (name, source) in FORMS {
        all.extend(differences(name, source)?);
    }
    let is_lost = |line: &&String| {
        line.ends_with(", callees ?") || line.ends_with(", callees only certain ?")
    };
    let lost: Vec<&String> = all.iter().filter(is_lost).collect();
    assert!(lost.is_empty(), "{lost:#?}");
    insta::assert_snapshot!(all.join("\n"), @r"
    default `probe` 1: `k . same ()`: symbols ?, callees Kind
    default `probe` 1: `k . same ()`: symbols ?, callees only certain Kind
    any `probe` 1: `k . same ()`: symbols ?, callees Kind
    any `probe` 1: `k . same ()`: symbols ?, callees only certain Kind
    variant `probe` 1: `Ok (k)`: symbols Result<Kind, _>, callees Ev
    variant `probe` 1: `x`: symbols Result<Kind, _>, callees Ev
    variant `probe` 1: `Ok (k)`: symbols Result<Kind, _>, callees only certain Ev
    variant `probe` 1: `x`: symbols Result<Kind, _>, callees only certain Ev
    variant `probe` 1: `Ok (k)`: symbols Result<Kind, _>, callees as before Ev
    variant `probe` 1: `x`: symbols Result<Kind, _>, callees as before Ev
    pointer `probe` 1: `Iterator :: next (& mut b)`: symbols ?, callees Option<Kind>
    pointer `probe` 1: `Iterator :: next (& mut b)`: symbols ?, callees only certain Option<Kind>
    deref `probe` 1: `x . tick ()`: symbols ?, callees u8
    deref `probe` 1: `x . tick ()`: symbols ?, callees only certain u8
    ");
    Ok(())
}

#[test]
fn a_mir_of_another_form_gives_no_calls() {
    let known = "fn probe_free() -> () {\n    _1 = free(const 1_u32) -> [return: bb1];\n}\n";
    assert_eq!(calls_of(known)["probe_free"], ["free"]);
    let other = "fn probe_free() -> () {\n    _1 = call free(const 1_u32) => bb1;\n}\n";
    assert_eq!(calls_of(other)["probe_free"], Vec::<String>::new());
}
