//! Integration tests of `#[no_alloc]`: which function a call, or a path that is passed on, leads
//! to, and what that means for the rule (`E0404`).
//!
//! Each program is the items below and an empty `main`. One that is accepted compiles as well, so
//! that what the rule accepts is a program of `rustc`.

use std::path::Path;
use std::process::Command;

const LABEL: &str = "#[derive(Clone)] pub struct Label { text: Option<Box<u8>> }\n";
const SMALL: &str = "#[derive(Clone)] pub struct Small { n: u32 }\n";
const HAND: &str = "pub struct Hand(u64);\n\
    impl Clone for Hand { fn clone(&self) -> Self { let _ = vec![1]; Hand(self.0) } }\n";
const CHEAP: &str = "pub struct Cheap(u64);\n\
    impl Clone for Cheap { fn clone(&self) -> Self { Cheap(self.0) } }\n";
const LOG: &str = "pub struct Log { lines: Vec<u64> }\n\
    impl Log { pub fn read(&self) -> usize { self.lines.to_vec().len() } \
    pub fn size(&self) -> usize { 1 } }\n";
const RING: &str = "struct Ring(u32);\nimpl Ring { fn push(&self) -> u32 { self.0 } }\n";
const LOST: &str = "fn lost<T: Default>() -> T { T::default() }\n";
const READERS: &str = "trait Rd { fn read(&self) -> usize; fn get(&self) -> usize; }\n\
    struct One; impl Rd for One { fn read(&self) -> usize { 1 } fn get(&self) -> usize { 1 } }\n\
    struct Two; impl Rd for Two { fn read(&self) -> usize { vec![1].len() } \
    fn get(&self) -> usize { vec![1].len() } }\n";

/// `impl Deref for of`, which gives its first field.
fn deref(of: &str, target: &str) -> String {
    format!(
        "impl std::ops::Deref for {of} {{ type Target = {target}; \
         fn deref(&self) -> &{target} {{ &self.0 }} }}\n"
    )
}

/// Runs `rsfx check` on the items. Returns whether it passes, and what it writes.
fn check(name: &str, items: &str) -> (bool, String) {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("no_alloc")
        .join(name);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("main.rsfx"), format!("{items}\nfn main() {{}}\n")).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(&dir)
        .args(["--work-dir", "work", "check", "main.rsfx"])
        .output()
        .unwrap();
    let text = [out.stdout, out.stderr].concat();
    (out.status.success(), String::from_utf8(text).unwrap())
}

/// Each of these is rejected for an allocation.
fn rejects(programs: &[(&str, String)]) {
    let wrong: Vec<String> = programs
        .iter()
        .filter_map(|(name, items)| {
            let (_, text) = check(name, items);
            let is_wrong = !text.contains("error[E0404]");
            is_wrong.then(|| format!("{name}: no E0404\n{text}"))
        })
        .collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Each of these passes.
fn accepts(programs: &[(&str, String)]) {
    let wrong: Vec<String> = programs
        .iter()
        .filter_map(|(name, items)| {
            let (passed, text) = check(name, items);
            (!passed).then(|| format!("{name}: rejected\n{text}"))
        })
        .collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Each of these has no `E0404`. `rustc` rejects them.
fn finds_nothing_in(programs: &[(&str, String)]) {
    let wrong: Vec<String> = programs
        .iter()
        .filter_map(|(name, items)| {
            let (_, text) = check(name, items);
            let is_wrong = text.contains("error[E0404]");
            is_wrong.then(|| format!("{name}: E0404\n{text}"))
        })
        .collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// The clone of a value, by a path or by a function that is passed on.
#[test]
fn an_allocation_is_found_through_a_path_that_names_a_trait() {
    rejects(&[
        (
            "by_the_trait",
            format!("{LABEL}#[no_alloc] fn t(l: &Label) -> Label {{ Clone::clone(l) }}"),
        ),
        (
            "passed_on",
            format!(
                "{LABEL}#[no_alloc] fn t(l: Option<&Label>) -> Option<Label> \
                 {{ l.map(Clone::clone) }}"
            ),
        ),
        (
            "std_by_trait",
            "#[no_alloc] fn t(s: &Vec<u8>) -> Vec<u8> { Clone::clone(s) }".to_string(),
        ),
        (
            "string_by_return",
            "#[no_alloc] fn t(s: &String) -> String { Clone::clone(s) }".to_string(),
        ),
        (
            "field_by_trait",
            "struct S { s: String }\n#[no_alloc] fn t(h: &S) -> String { Clone::clone(&h.s) }"
                .to_string(),
        ),
        (
            "box_passed_on",
            "#[no_alloc] fn t(b: Option<&Box<u8>>) -> Option<Box<u8>> { b.map(Clone::clone) }"
                .to_string(),
        ),
        (
            "box_by_trait_let",
            "#[no_alloc] fn t(b: &Box<u8>) -> u8 { let c: Box<u8> = Clone::clone(b); *c }"
                .to_string(),
        ),
        // `Self` of a trait of the program is what the value is to be, too.
        (
            "twin_of_what_a_box_holds",
            "trait Twin { fn twin(&self) -> Self; }\nstruct Small;\n\
             impl Twin for Small { fn twin(&self) -> Self { let _ = vec![1]; Small } }\n\
             impl Twin for Box<Small> { fn twin(&self) -> Self { todo!() } }\n\
             #[no_alloc] fn t(b: &Box<Small>) { let _s: Small = Twin::twin(b); }"
                .to_string(),
        ),
    ]);
}

#[test]
fn an_allocation_is_found_behind_a_default_method_and_a_deref() {
    let make = "trait Tr { fn make(&self) -> Vec<u8> { vec![1] } }\nimpl Tr for Log {}\n";
    let outer = deref("Outer", "Log");
    let text = deref("Outer", "String");
    let own = deref("Outer", "Hand");
    let bytes = deref("Outer", "Vec<u8>");
    rejects(&[
        (
            "default_method",
            format!("{LOG}{make}#[no_alloc] fn t(l: &Log) -> usize {{ l.make().len() }}"),
        ),
        (
            "default_by_type",
            format!("{LOG}{make}#[no_alloc] fn t(l: &Log) -> usize {{ Log::make(l).len() }}"),
        ),
        (
            "blanket",
            format!(
                "{LOG}trait Tr {{ fn make(&self) -> Vec<u8>; }}\n\
                 impl<T> Tr for T {{ fn make(&self) -> Vec<u8> {{ vec![1] }} }}\n\
                 #[no_alloc] fn t(l: &Log) -> usize {{ l.make().len() }}"
            ),
        ),
        (
            "deref",
            format!(
                "{LOG}struct Outer(Log);\n{outer}#[no_alloc] fn t(o: &Outer) -> usize {{ o.read() }}"
            ),
        ),
        (
            "deref_std_named",
            format!(
                "struct Outer(Vec<u8>);\n{bytes}\
                 #[no_alloc] fn t(o: &Outer) -> usize {{ o.to_vec().len() }}"
            ),
        ),
        (
            "deref_std_typed",
            format!(
                "struct Outer(String);\n{text}\
                 #[no_alloc] fn t(o: &Outer) -> usize {{ o.repeat(2).len() }}"
            ),
        ),
        (
            "deref_to_own_clone",
            format!(
                "{HAND}struct Outer(Hand);\n{own}\
                 #[no_alloc] fn t(o: Outer) -> Hand {{ let h = o.clone(); h }}"
            ),
        ),
        (
            "impl_for_slice",
            "trait Tr { fn twin(&self) -> usize; }\n\
             impl Tr for [u8] { fn twin(&self) -> usize { vec![1].len() } }\n\
             #[no_alloc] fn t(s: &[u8]) -> usize { s.twin() }"
                .to_string(),
        ),
        // The method that `Vec` has of its own comes before that of the trait.
        (
            "own_first",
            "trait Tr { fn push(&self, n: u8); }\nimpl Tr for Vec<u8> { fn push(&self, _: u8) {} }\n\
             #[no_alloc] fn t(v: &mut Vec<u8>) { v.push(1) }"
                .to_string(),
        ),
        (
            "own_first_path",
            "trait Tr { fn push(&mut self, n: u8); }\n\
             impl Tr for Vec<u8> { fn push(&mut self, _: u8) {} }\n\
             #[no_alloc] fn t(v: &mut Vec<u8>) { Vec::push(v, 1) }"
                .to_string(),
        ),
    ]);
}

/// A default method that calls another one of `Self`, which one type writes without an allocation and
/// another one with it.
const SHAPES: &str = "trait Shape { fn area(&self) -> usize; \
    fn twice(&self) -> usize { self.area() * 2 } }\n\
    struct Sq(usize); impl Shape for Sq { fn area(&self) -> usize { self.0 } }\n\
    struct Poly(Vec<u8>); impl Shape for Poly { fn area(&self) -> usize { self.0.to_vec().len() } }\n";

/// In a function that a trait provides, or that is found behind a `Deref`, it is not known which
/// function of `Self` or of a type parameter is called.
#[test]
fn what_a_given_function_calls_on_self_or_on_a_bound_is_not_followed() {
    let (to_sq, to_of) = (deref("Outer", "Sq"), deref("Outer", "Of<One>"));
    accepts(&[
        (
            "template_beside",
            format!("{SHAPES}#[no_alloc] fn t(s: &Sq) -> usize {{ s.twice() }}"),
        ),
        (
            "template_by_type",
            format!("{SHAPES}#[no_alloc] fn t(s: &Sq) -> usize {{ Sq::twice(s) }}"),
        ),
        (
            "template_qualified",
            format!("{SHAPES}#[no_alloc] fn t(s: &Sq) -> usize {{ <Sq as Shape>::twice(s) }}"),
        ),
        (
            "template_called_by_a_method",
            format!(
                "{SHAPES}impl Sq {{ fn four(&self) -> usize {{ self.twice() * 2 }} }}\n\
                 #[no_alloc] fn t(s: &Sq) -> usize {{ s.four() }}"
            ),
        ),
        (
            "template_behind",
            format!(
                "{SHAPES}struct Outer(Sq);\n{to_sq}#[no_alloc] fn t(o: &Outer) -> usize {{ o.twice() }}"
            ),
        ),
        (
            "template_of_a_function",
            "trait Tr { fn make() -> usize; fn all(&self) -> usize { Self::make() } }\n\
             struct One; impl Tr for One { fn make() -> usize { 1 } }\n\
             struct Two; impl Tr for Two { fn make() -> usize { vec![1].len() } }\n\
             #[no_alloc] fn t(o: &One) -> usize { o.all() }"
                .to_string(),
        ),
        (
            "template_of_a_written_default",
            "trait Tr { fn one(&self) -> usize { vec![1].len() } fn all(&self) -> usize { self.one() } }\n\
             struct One; impl Tr for One { fn one(&self) -> usize { 1 } }\n\
             #[no_alloc] fn t(o: &One) -> usize { o.all() }"
                .to_string(),
        ),
        // Also in a function that the given one calls.
        (
            "template_through_a_function",
            format!(
                "{READERS}fn read<T: Rd>(x: &T) -> usize {{ x.read() }}\n\
                 trait Ext: Rd + Sized {{ fn go(&self) -> usize {{ read(self) }} }}\nimpl Ext for One {{}}\n\
                 #[no_alloc] fn t(o: &One) -> usize {{ o.go() }}"
            ),
        ),
        (
            "blanket_of_a_bound",
            format!(
                "{READERS}trait Ext {{ fn go(&self) -> usize; }}\n\
                 impl<T: Rd> Ext for T {{ fn go(&self) -> usize {{ self.read() }} }}\n\
                 #[no_alloc] fn t(o: &One) -> usize {{ o.go() }}"
            ),
        ),
        (
            "deref_to_a_generic_type",
            format!(
                "{READERS}struct Of<T>(T);\n\
                 impl<T: Rd> Of<T> {{ fn go(&self) -> usize {{ self.0.read() }} }}\n\
                 struct Outer(Of<One>);\n{to_of}#[no_alloc] fn t(o: &Outer) -> usize {{ o.go() }}"
            ),
        ),
    ]);
    let helper = "fn helper() -> usize { vec![1].len() }\nstruct One; impl Tr for One {}\n";
    rejects(&[
        // What is certain is followed, however deep.
        (
            "given_calls_a_function",
            format!(
                "trait Tr {{ fn all(&self) -> usize {{ helper() }} }}\n{helper}\
                 #[no_alloc] fn t(o: &One) -> usize {{ o.all() }}"
            ),
        ),
        (
            "given_makes_a_box",
            "trait Tr { fn all(&self) -> Box<u8> { Box::new(1) } }\nstruct One; impl Tr for One {}\n\
             #[no_alloc] fn t(o: &One) -> usize { usize::from(*o.all()) }"
                .to_string(),
        ),
        // A path that names the trait leads to any of its functions.
        (
            "template_by_path",
            format!("{SHAPES}#[no_alloc] fn t(s: &Sq) -> usize {{ Shape::twice(s) }}"),
        ),
        (
            "template_in_both_ways",
            format!("{SHAPES}#[no_alloc] fn t(s: &Sq) -> usize {{ s.twice() + Shape::twice(s) }}"),
        ),
        (
            "template_of_a_body",
            format!(
                "{SHAPES}#[no_alloc] fn t() -> usize \
                 {{ struct W; impl Shape for W {{ fn area(&self) -> usize {{ 1 }} }} W.twice() }}"
            ),
        ),
        (
            "bound_through_a_function",
            format!(
                "{READERS}fn read<T: Rd>(x: &T) -> usize {{ x.read() }}\n\
                 #[no_alloc] fn t(o: &One) -> usize {{ read(o) }}"
            ),
        ),
    ]);
}

/// It is not certain what `Self` is, or which `impl` is meant: each function of the trait counts.
#[test]
fn a_path_through_a_trait_with_a_doubtful_self_leads_to_each_function() {
    let sizes = "struct Log;\ntrait Tr { fn size(&self) -> usize; }\n\
                 impl Tr for Log { fn size(&self) -> usize { 1 } }\n\
                 impl<T: Tr> Tr for &T { fn size(&self) -> usize { vec![1].len() } }\n";
    let by_value = "struct Log;\ntrait Tr { fn size(self) -> usize; }\n\
                    impl Tr for Log { fn size(self) -> usize { 1 } }\n\
                    impl Tr for &Log { fn size(self) -> usize { vec![1].len() } }\n";
    let twin = |ret: &str, some: &str| {
        format!(
            "struct Small;\ntrait Twin: Sized {{ fn twin(&self) -> {ret}; }}\n\
             impl Twin for Small {{ fn twin(&self) -> {ret} {{ let _ = vec![1]; {some} }} }}\n\
             impl Twin for Box<Small> {{ fn twin(&self) -> {ret} {{ todo!() }} }}\n"
        )
    };
    let (in_option, in_result, in_tuple) = (
        twin("Option<Self>", "Some(Small)"),
        twin("Result<Self, u8>", "Ok(Small)"),
        twin("(Self, u8)", "(Small, 1)"),
    );
    let made =
        "struct Made; impl Default for Made { fn default() -> Self { let _ = vec![1]; Made } }\n";
    let id = "struct Id; impl PartialEq for Id { fn eq(&self, _: &Id) -> bool { vec![1].len() == 1 } }\n";
    let conv = "trait Conv<T> { fn conv(&self) -> usize { vec![1].len() } }\nstruct Log;\n\
                impl Conv<u8> for Log {}\nimpl Conv<u16> for Log { fn conv(&self) -> usize { 1 } }\n";
    rejects(&[
        (
            "self_is_a_reference",
            format!("{sizes}#[no_alloc] fn t(l: &Log) -> usize {{ Tr::size(&l) }}"),
        ),
        (
            "self_is_a_reference_by_value",
            format!("{by_value}#[no_alloc] fn t(l: &Log) -> usize {{ Tr::size(l) }}"),
        ),
        (
            "self_is_a_reference_passed",
            format!(
                "{by_value}#[no_alloc] fn t(l: Option<&Log>) -> usize {{ l.map_or(0, Tr::size) }}"
            ),
        ),
        (
            "self_in_an_option",
            format!(
                "{in_option}#[no_alloc] fn t(b: &Box<Small>) -> Option<Small> {{ Twin::twin(b) }}"
            ),
        ),
        (
            "self_in_a_result",
            format!(
                "{in_result}#[no_alloc] fn t(b: &Box<Small>) -> Result<Small, u8> {{ Twin::twin(b) }}"
            ),
        ),
        (
            "self_in_a_tuple",
            format!(
                "{in_tuple}#[no_alloc] fn t(b: &Box<Small>) -> (Small, u8) {{ Twin::twin(b) }}"
            ),
        ),
        (
            "default_of_a_field",
            format!(
                "{made}#[derive(Default)] struct Holds {{ m: Made }}\n\
                 #[no_alloc] fn t() -> Holds {{ let h: Holds = Default::default(); h }}"
            ),
        ),
        (
            "default_in_a_tuple",
            format!(
                "{made}#[no_alloc] fn t() -> u8 {{ let h: (Made, u8) = Default::default(); h.1 }}"
            ),
        ),
        (
            "default_of_a_field_in_a_body",
            format!(
                "{made}#[no_alloc] fn t() -> usize {{ #[derive(Default)] struct Holds {{ m: Made }} \
                 let h: Holds = Default::default(); std::mem::size_of_val(&h.m) }}"
            ),
        ),
        (
            "eq_of_a_field",
            format!(
                "{id}#[derive(PartialEq)] struct Pair(Id);\n\
                 #[no_alloc] fn t(a: &Pair, b: &Pair) -> bool {{ PartialEq::eq(a, b) }}"
            ),
        ),
        (
            "eq_in_an_option",
            format!(
                "{id}#[no_alloc] fn t(a: &Option<Id>, b: &Option<Id>) -> bool {{ PartialEq::eq(a, b) }}"
            ),
        ),
        (
            "two_impls_by_arguments",
            format!("{conv}#[no_alloc] fn t(l: &Log) -> usize {{ Conv::<u8>::conv(l) }}"),
        ),
    ]);
    accepts(&[
        (
            "self_is_not_a_reference",
            format!("{sizes}#[no_alloc] fn t(l: &Log) -> usize {{ Tr::size(l) }}"),
        ),
        (
            "default_of_a_number",
            format!("{made}#[no_alloc] fn t() -> u32 {{ let n: u32 = Default::default(); n }}"),
        ),
        (
            "eq_of_numbers",
            format!("{id}#[no_alloc] fn t(a: &u8, b: &u8) -> bool {{ PartialEq::eq(a, b) }}"),
        ),
        // As `Log::conv`, which is the one that `Log` writes.
        (
            "two_impls_qualified",
            format!("{conv}#[no_alloc] fn t(l: &Log) -> usize {{ <Log as Conv<u16>>::conv(l) }}"),
        ),
        // The value may be of any type with the trait, and the path does not name the trait.
        (
            "dyn_qualified",
            "trait Tr { fn size(&self) -> usize; }\n\
             struct S; impl Tr for S { fn size(&self) -> usize { vec![1].len() } }\n\
             #[no_alloc] fn t(x: &dyn Tr) -> usize { <dyn Tr as Tr>::size(x) }"
                .to_string(),
        ),
    ]);
}

/// A `use` may give the `Clone` of the standard library another name.
#[test]
fn a_clone_is_found_under_another_name_of_its_trait() {
    let hand = "struct Hand(u8); \
                impl Cl for Hand { fn clone(&self) -> Self { let _ = vec![1]; Hand(self.0) } }\n";
    let used = format!("use std::clone::Clone as Cl;\n{hand}");
    rejects(&[
        (
            "renamed_clone_of_a_field",
            format!(
                "{used}#[derive(Clone)] struct Holds {{ hand: Hand }}\n\
                 #[no_alloc] fn t(h: &Holds) -> Holds {{ h.clone() }}"
            ),
        ),
        (
            "renamed_clone_in_an_option",
            format!("{used}#[no_alloc] fn t(h: &Option<Hand>) -> Option<Hand> {{ h.clone() }}"),
        ),
        (
            "renamed_clone_cloned",
            format!("{used}#[no_alloc] fn t(h: Option<&Hand>) -> Option<Hand> {{ h.cloned() }}"),
        ),
        (
            "renamed_clone_by_a_module",
            format!(
                "mod names {{ pub use std::clone::Clone as Cl; }}\nuse names::Cl;\n{hand}\
                 #[derive(Clone)] struct Holds {{ hand: Hand }}\n\
                 #[no_alloc] fn t(h: &Holds) -> Holds {{ h.clone() }}"
            ),
        ),
    ]);
}

/// What only the text of a call declares for a type of the body, and a default method for a type of
/// the standard library.
#[test]
fn a_method_that_comes_before_the_one_of_the_name_is_not_passed_over() {
    let (open, close) = ("(".repeat(70), ")".repeat(70));
    let inner = "struct Inner; impl Inner { fn tick(&self) -> usize { vec![1].len() } }\n\
                 trait Tr { fn tick(&self) -> usize { 2 } }\n";
    accepts(&[
        (
            "declared_in_the_text_of_a_call",
            format!(
                "macro_rules! deep {{ ($i:item) => {{{{ $i let _ = {open}1{close}; }}}}; }}\n\
                 #[no_alloc] fn t() {{ trait T {{ fn push(&self, n: u32); }} struct S; \
                 deep!(impl T for S {{ fn push(&self, _: u32) {{}} }}); S.push(1); }}"
            ),
        ),
        (
            "default_of_manually_drop",
            format!(
                "{inner}impl Tr for std::mem::ManuallyDrop<Inner> {{}}\n\
                 #[no_alloc] fn t(x: &std::mem::ManuallyDrop<Inner>) -> usize {{ x.tick() }}"
            ),
        ),
        (
            "default_of_pin",
            format!(
                "{inner}impl<'a> Tr for std::pin::Pin<&'a Inner> {{}}\n\
                 #[no_alloc] fn t(x: &std::pin::Pin<&Inner>) -> usize {{ x.tick() }}"
            ),
        ),
    ]);
}

/// What was rejected for a function of the same name that the call does not lead to.
#[test]
fn a_call_that_leads_to_another_function_is_accepted() {
    let ring = deref("Outer", "Ring");
    let (to_ring, to_v, to_w) = (deref("W", "Ring"), deref("V", "Ring"), deref("W", "V"));
    accepts(&[
        (
            "small_by_trait_beside_hand",
            format!("{SMALL}{HAND}#[no_alloc] fn t(s: &Small) -> Small {{ Clone::clone(s) }}"),
        ),
        (
            "small_passed_beside_hand",
            format!(
                "{SMALL}{HAND}#[no_alloc] fn t(s: Option<&Small>) -> Option<Small> \
                 {{ s.map(Clone::clone) }}"
            ),
        ),
        (
            "std_by_trait_beside_hand",
            format!("{HAND}#[no_alloc] fn t(s: &u32) -> u32 {{ Clone::clone(s) }}"),
        ),
        (
            "deref_own_push",
            format!(
                "{RING}struct Outer(Ring);\n{ring}#[no_alloc] fn t(o: &Outer) -> u32 {{ o.push() }}"
            ),
        ),
        (
            "deref_clone_plain",
            "struct Outer(Vec<u8>, u32);\n\
             impl std::ops::Deref for Outer { type Target = u32; fn deref(&self) -> &u32 { &self.1 } }\n\
             #[no_alloc] fn t(o: Outer) -> u32 { let n = o.clone(); std::mem::forget(o); n }"
                .to_string(),
        ),
        (
            "body_derived_cmp",
            "struct Log; impl Log { fn cmp(&self, _: &Log) -> usize { vec![1].len() } }\n\
             #[no_alloc] fn t() -> bool \
             { #[derive(PartialEq, Eq, PartialOrd, Ord)] struct W(u8); W(1).cmp(&W(2)).is_lt() }"
                .to_string(),
        ),
        (
            "body_deref_own_push",
            format!("{RING}#[no_alloc] fn t() -> u32 {{ struct W(Ring); {to_ring} W(Ring(1)).push() }}"),
        ),
        (
            "body_two_derefs",
            format!(
                "{RING}#[no_alloc] fn t() -> u32 \
                 {{ struct V(Ring); {to_v} struct W(V); {to_w} W(V(Ring(1))).push() }}"
            ),
        ),
        (
            "ref_path_clone",
            "#[no_alloc] fn t<'a>(s: &'a String) -> &'a String { <&String>::clone(&s) }".to_string(),
        ),
        (
            "ref_path_clone_hand",
            format!("{HAND}#[no_alloc] fn t<'a>(h: &'a Hand) -> &'a Hand {{ <&Hand>::clone(&h) }}"),
        ),
        // The derived clone of `Holds` calls the derived one of `In`.
        (
            "field_inherent",
            "#[derive(Clone, Copy)] struct In(u8);\n\
             impl In { fn clone(&self) -> usize { vec![1].len() } }\n\
             #[derive(Clone)] struct Holds { it: In }\n\
             #[no_alloc] fn t(h: &Holds) -> Holds { h.clone() }"
                .to_string(),
        ),
    ]);
}

/// `&&T` is not taken for `T`: what is cloned may be a reference.
const REFERENCES: &[(&str, &str)] = &[
    (
        "nested_by_trait",
        "#[no_alloc] fn t<'a>(s: &'a Vec<u8>) -> &'a Vec<u8> { Clone::clone(&s) }",
    ),
    (
        "nested_items",
        "#[no_alloc] fn t(all: &[&String]) -> usize \
         { all.iter().map(Clone::clone).map(|s: &String| s.len()).sum() }",
    ),
    (
        "nested_items_label",
        "#[derive(Clone)] pub struct Label { text: Option<Box<u8>> }\n\
         #[no_alloc] fn t(all: &[&Label]) -> usize \
         { all.iter().map(Clone::clone).filter(|s: &&Label| s.text.is_some()).count() }",
    ),
    (
        "nested_pattern",
        "#[no_alloc] fn t(s: &Option<&String>) -> usize \
         { if let Some(x) = s { let y: &String = Clone::clone(x); y.len() } else { 0 } }",
    ),
    (
        "nested_for",
        "#[no_alloc] fn t(all: &Vec<&String>) -> usize \
         { let mut n = 0; for x in all { let y: &String = Clone::clone(x); n += y.len(); } n }",
    ),
    (
        "nested_field",
        "struct S<'a> { s: &'a String }\n\
         #[no_alloc] fn t(h: &S<'_>) -> usize { let y: &String = Clone::clone(&h.s); y.len() }",
    ),
    (
        "nested_closure",
        "#[no_alloc] fn t(all: &[&String]) -> usize \
         { all.iter().map(|s| { let y: &String = Clone::clone(s); y.len() }).sum() }",
    ),
    (
        "nested_alias",
        "type R<'a> = &'a String;\n\
         #[no_alloc] fn t(r: &R<'_>) -> usize { let y: &String = Clone::clone(r); y.len() }",
    ),
    (
        "nested_generic",
        "struct Of<T>(T);\n\
         #[no_alloc] fn t(h: &Of<&String>) -> usize { let y: &String = Clone::clone(&h.0); y.len() }",
    ),
    (
        "nested_tuple",
        "#[no_alloc] fn t(h: &(&String, u8)) -> usize \
         { let (s, _) = h; let y: &String = Clone::clone(s); y.len() }",
    ),
    (
        "nested_struct_pattern",
        "struct Ho<'a> { s: &'a String }\n\
         #[no_alloc] fn t(h: &Ho<'_>) -> usize \
         { let Ho { s: x } = h; let y: &String = Clone::clone(x); y.len() }",
    ),
    (
        "nested_struct_pattern_parameter",
        "struct Ho<'a> { s: &'a String }\n\
         #[no_alloc] fn t(Ho { s: x }: &Ho<'_>) -> usize { let y: &String = Clone::clone(x); y.len() }",
    ),
    (
        "nested_struct_pattern_closure",
        "struct Ho<'a> { s: &'a String }\n\
         #[no_alloc] fn t(all: &[Ho<'_>]) -> usize \
         { all.iter().map(|Ho { s: x }| { let y: &String = Clone::clone(x); y.len() }).sum() }",
    ),
    (
        "nested_struct_pattern_in_option",
        "struct Ho<'a> { s: &'a String }\n\
         #[no_alloc] fn t(h: &Option<Ho<'_>>) -> usize \
         { if let Some(Ho { s: x }) = h { let y: &String = Clone::clone(x); y.len() } else { 0 } }",
    ),
    (
        "nested_tuple_struct_pattern",
        "struct Ho<'a>(&'a String);\n\
         #[no_alloc] fn t(h: &Ho<'_>) -> usize \
         { let Ho(x) = h; let y: &String = Clone::clone(x); y.len() }",
    ),
    (
        "nested_variant_pattern",
        "enum En<'a> { A(&'a String), B { s: &'a String } }\n\
         #[no_alloc] fn t(h: &En<'_>) -> usize { match h { \
         En::A(x) => { let y: &String = Clone::clone(x); y.len() } \
         En::B { s } => { let y: &String = Clone::clone(s); y.len() } } }",
    ),
    // The field is written as a `&&T` of a type parameter.
    (
        "nested_field_of_a_body",
        "#[no_alloc] fn t(s: &String) -> usize { enum Ev<'a, T> { Some(&'a &'a T), Not } \
         let e: Ev<String> = Ev::Some(&s); \
         if let Ev::Some(x) = e { let y: &String = Clone::clone(x); y.len() } else { 0 } }",
    ),
];

#[test]
fn the_clone_of_a_reference_to_a_reference_is_accepted() {
    let programs: Vec<(&str, String)> = REFERENCES
        .iter()
        .map(|(name, items)| (*name, items.to_string()))
        .collect();
    accepts(&programs);
}

/// Where the program writes a `clone` that allocates, such a call is taken for one of any `clone`.
#[test]
fn the_clone_of_a_reference_to_a_reference_beside_a_clone_is_as_for_an_unknown_one() {
    let names: Vec<String> = REFERENCES
        .iter()
        .map(|(name, _)| format!("{name}_beside_hand"))
        .collect();
    let programs: Vec<(&str, String)> = names
        .iter()
        .zip(REFERENCES)
        .map(|(name, (_, items))| (name.as_str(), format!("{HAND}{items}")))
        .collect();
    rejects(&programs);
}

#[test]
fn what_a_value_is_to_be_may_tell_self() {
    let own = deref("Own", "Small");
    accepts(&[
        (
            "small_by_trait",
            format!("{SMALL}#[no_alloc] fn t(s: &Small) -> Small {{ Clone::clone(s) }}"),
        ),
        (
            "rc_by_trait",
            "use std::rc::Rc;\n\
             #[no_alloc] fn t(s: &Rc<Vec<u8>>) -> Rc<Vec<u8>> { Clone::clone(s) }"
                .to_string(),
        ),
        (
            "expected_by_return",
            format!("{SMALL}#[no_alloc] fn t(b: &Box<Small>) -> Small {{ Clone::clone(b) }}"),
        ),
        (
            "expected_by_let",
            format!(
                "{SMALL}#[no_alloc] fn t(b: &Box<Small>) -> u32 \
                 {{ let s: Small = Clone::clone(b); s.n }}"
            ),
        ),
        (
            "expected_by_argument",
            format!(
                "{SMALL}fn take(s: Small) -> u32 {{ s.n }}\n\
                 #[no_alloc] fn t(b: &Box<Small>) -> u32 {{ take(Clone::clone(b)) }}"
            ),
        ),
        (
            "expected_of_deref",
            format!(
                "{SMALL}#[derive(Clone)] struct Own(Box<Small>);\n{own}\
                 #[no_alloc] fn t(b: &Own) -> Small {{ Clone::clone(b) }}"
            ),
        ),
        // Nothing tells whether it is to give a `Box`, and the call may not clone one.
        (
            "box_by_trait",
            "#[no_alloc] fn t(b: &Box<u8>) -> Box<u8> { Clone::clone(b) }".to_string(),
        ),
    ]);
}

#[test]
fn a_type_of_a_body_may_have_the_method() {
    let blanket = "trait Tr { fn twin(&self) -> usize; }\n\
                   impl<T: Send> Tr for T { fn twin(&self) -> usize { vec![1].len() } }\n";
    let bound = "trait Tr { fn twin(&self) -> usize; }\ntrait Mark {} impl Mark for Vec<u8> {}\n\
                 impl<T: Mark> Tr for T { fn twin(&self) -> usize { vec![1].len() } }\n";
    let as_ref = "trait Tr { fn twin(&self) -> usize; }\n\
                  impl<T: AsRef<[u8]>> Tr for T { fn twin(&self) -> usize { vec![1].len() } }\n";
    let to_bytes = deref("W", "Vec<u8>");
    let to_log = deref("W", "Log");
    let to_label = deref("W", "Label");
    let shown = "impl std::fmt::Display for W \
                 { fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result \
                 { f.write_str(\"a\") } }";
    rejects(&[
        (
            "body_unsure_blanket",
            format!("{blanket}#[no_alloc] fn t() -> usize {{ struct S; S.twin() }}"),
        ),
        (
            "body_unsure_blanket_path",
            format!("{blanket}#[no_alloc] fn t() -> usize {{ struct S; S::twin(&S) }}"),
        ),
        (
            "body_unsure_blanket_boxed",
            format!(
                "{blanket}{LOST}\
                 #[no_alloc] fn t() -> usize {{ struct S; let b: Box<S> = lost(); b.twin() }}"
            ),
        ),
        (
            "body_blanket_behind",
            format!(
                "{as_ref}#[no_alloc] fn t(v: Vec<u8>) -> usize \
                 {{ struct W(Vec<u8>); {to_bytes} let w = W(v); w.twin() }}"
            ),
        ),
        (
            "body_blanket_behind_bound",
            format!(
                "{bound}#[no_alloc] fn t(v: Vec<u8>) -> usize \
                 {{ struct W(Vec<u8>); {to_bytes} let w = W(v); w.twin() }}"
            ),
        ),
        (
            "body_impl_by_macro",
            "macro_rules! give { () => { impl W { fn read(&self) -> usize { vec![1].len() } } }; }\n\
             #[no_alloc] fn t() -> usize { struct W; give!(); W.read() }"
                .to_string(),
        ),
        (
            "body_to_string",
            format!("#[no_alloc] fn t() -> usize {{ struct W; {shown} W.to_string().len() }}"),
        ),
        (
            "body_path_to_string",
            format!("#[no_alloc] fn t() -> usize {{ struct W; {shown} W::to_string(&W).len() }}"),
        ),
        (
            "body_self_to_string",
            format!(
                "#[no_alloc] fn t() -> usize {{ struct W; {shown} \
                 impl W {{ fn n(&self) -> usize {{ Self::to_string(self).len() }} }} W.n() }}"
            ),
        ),
        (
            "body_path_collect",
            "#[no_alloc] fn t() -> usize { struct W(u8); \
             impl Iterator for W { type Item = u8; fn next(&mut self) -> Option<u8> { None } } \
             W::collect::<Vec<u8>>(W(2)).len() }"
                .to_string(),
        ),
        (
            "body_deref_module",
            format!(
                "{LOG}#[no_alloc] fn t(log: Log) -> usize \
                 {{ struct W(Log); {to_log} let w = W(log); w.read() }}"
            ),
        ),
        (
            "body_deref_std",
            format!(
                "#[no_alloc] fn t(v: Vec<u8>) -> usize \
                 {{ struct W(Vec<u8>); {to_bytes} let w = W(v); w.to_vec().len() }}"
            ),
        ),
        (
            "body_deref_clone",
            format!(
                "{LABEL}#[no_alloc] fn t(l: Label) -> Label \
                 {{ struct W(Label); {to_label} let w = W(l); w.clone() }}"
            ),
        ),
    ]);
}

#[test]
fn a_type_by_an_alias_of_the_body_is_told_by_the_name_of_the_method() {
    let hot = "struct Hot; impl Hot { fn read(&self) -> usize { vec![1].len() } }\n";
    rejects(&[
        (
            "body_alias_of_reference",
            format!(
                "{LOG}#[no_alloc] fn t(log: &Log) -> usize {{ type R<'a> = &'a Log; let r: R = log; r.read() }}"
            ),
        ),
        (
            "body_alias_behind",
            "#[no_alloc] fn t(v: Vec<u8>) -> usize { type V = Vec<u8>; struct Q; \
             impl Q { fn to_vec(&self) -> usize { 1 } } struct W(V); \
             impl std::ops::Deref for W { type Target = V; fn deref(&self) -> &V { &self.0 } } \
             let w = W(v); w.to_vec().len() + Q.to_vec() }"
                .to_string(),
        ),
        (
            "body_alias_path_push",
            "#[no_alloc] fn t(v: &mut Vec<u8>) { type Buf = Vec<u8>; Buf::push(v, 1) }".to_string(),
        ),
    ]);
    accepts(&[
        (
            "body_alias_own",
            format!(
                "{hot}#[no_alloc] fn t() -> usize {{ struct W; impl W {{ fn read(&self) -> usize {{ 1 }} }} \
                 type R<'a> = &'a W; let r: R = &W; r.read() }}"
            ),
        ),
        (
            "body_alias_own_push",
            "#[no_alloc] fn t() -> usize { struct W; impl W { fn push(&self) -> usize { 1 } } \
             type R<'a> = &'a W; let r: R = &W; r.push() }"
                .to_string(),
        ),
        (
            "body_alias_in_body",
            format!(
                "struct Log; impl Log {{ fn read(&self) -> usize {{ 1 }} }}\n{hot}\
                 #[no_alloc] fn t(log: &Log) -> usize {{ struct Q; impl Q {{ fn read(&self) -> usize {{ 1 }} }} \
                 type R<'a> = &'a Log; let r: R = log; r.read() + Q.read() }}"
            ),
        ),
        (
            "body_alias_provided",
            "struct Log;\ntrait Tr { fn make(&self) -> usize { 1 } }\nimpl Tr for Log {}\n\
             struct Hot; impl Hot { fn make(&self) -> usize { vec![1].len() } }\n\
             #[no_alloc] fn t(log: &Log) -> usize { type R<'a> = &'a Log; let r: R = log; r.make() }"
                .to_string(),
        ),
    ]);
}

#[test]
fn a_clone_of_which_the_type_is_not_certain_is_as_for_any_of_them() {
    let field = "struct H<'a> { id: R<'a> } let h = H { id: n };";
    rejects(&[
        (
            "bound_clone_path",
            format!("{HAND}#[no_alloc] fn t<T: Clone>(x: &T) -> T {{ Clone::clone(x) }}"),
        ),
        (
            "alias_field_type_path",
            format!(
                "{HAND}#[no_alloc] fn t(n: &u32) -> u32 \
                 {{ type R<'a> = &'a u32; {field} **Clone::clone(&&h.id) }}"
            ),
        ),
        (
            "alias_field_type_path_one",
            format!(
                "{HAND}#[no_alloc] fn t(n: &u32) -> u32 \
                 {{ type R<'a> = &'a u32; {field} *Clone::clone(&h.id) }}"
            ),
        ),
        (
            "nested_method",
            "#[no_alloc] fn t(all: &[&String]) -> usize \
             { all.iter().map(|s| { let y: &String = s.clone(); y.len() }).sum() }"
                .to_string(),
        ),
    ]);
    accepts(&[
        (
            "bound_clone",
            format!("{HAND}#[no_alloc] fn t<T: Clone>(x: &T) -> T {{ x.clone() }}"),
        ),
        (
            "bound_own_clone",
            "trait Mk { fn clone(&self) -> usize { vec![1].len() } }\nimpl Mk for u8 {}\n\
             #[no_alloc] fn t<T: Mk>(x: &T) -> usize { x.clone() }"
                .to_string(),
        ),
        (
            "ref_of_option_ref",
            format!(
                "{LABEL}#[no_alloc] fn t(l: &Option<&Label>) -> Option<Label> {{ l.map(Clone::clone) }}"
            ),
        ),
        (
            "option_ref_by_method",
            format!(
                "{LABEL}#[no_alloc] fn t(l: &Option<&Label>) -> usize \
                 {{ let c = l.clone(); usize::from(c.is_some()) }}"
            ),
        ),
    ]);
}

#[test]
fn the_clone_of_a_reference_to_a_type_that_is_not_clone_copies_it() {
    let holds = "pub struct Holds { v: Vec<u8> }\n\
                 #[no_alloc] fn t<'a>(h: &'a Holds) -> &'a Holds { h.clone() }";
    accepts(&[
        ("copies_ref", holds.to_string()),
        (
            "copies_ref_unexpanded",
            format!("thread_local! {{ static N: u8 = const {{ 1 }}; }}\n{holds}"),
        ),
        (
            "copies_ref_unexpanded_in_body",
            format!(
                "fn other() -> u8 {{ thread_local! {{ static N: u8 = const {{ 1 }}; }} N.with(|n| *n) }}\n{holds}"
            ),
        ),
        (
            "field_body_alias",
            format!(
                "{HAND}#[no_alloc] fn t() -> u32 \
                 {{ type Id = u32; #[derive(Clone)] struct H {{ id: Id }} let h = H {{ id: 1 }}; h.clone().id }}"
            ),
        ),
        (
            "field_body_alias_ref",
            format!(
                "{HAND}#[no_alloc] fn t(n: &u32) -> u32 {{ type R<'a> = &'a u32; \
                 #[derive(Clone)] struct H<'a> {{ id: R<'a> }} let h = H {{ id: n }}; *h.clone().id }}"
            ),
        ),
        (
            "field_param",
            format!(
                "{HAND}#[derive(Clone)] struct Of<T> {{ it: T }}\n\
                 #[no_alloc] fn t<T: Clone>(h: &Of<T>) -> Of<T> {{ h.clone() }}"
            ),
        ),
    ]);
    rejects(&[(
        "field_hand",
        format!(
            "{HAND}#[derive(Clone)] struct Holds {{ hand: Hand }}\n\
             #[no_alloc] fn t(h: &Holds) -> Holds {{ h.clone() }}"
        ),
    )]);
}

/// Several traits give a method, or the `impl`s of a slice do, and it is not certain which one is
/// called.
#[test]
fn a_method_of_which_it_is_not_certain_is_as_by_the_names() {
    let sure = "mod a { pub trait A { fn show(&self) -> usize { 1 } } impl A for super::Log {} }\n\
                mod b { pub trait B { fn show(&self) -> usize; } \
                impl<T: Into<u64>> B for T { fn show(&self) -> usize { vec![1].len() } } }\n\
                use a::A; use b::B;\n";
    accepts(&[
        (
            "sure_and_unsure",
            format!("{LOG}{sure}#[no_alloc] fn t(l: &Log) -> usize {{ l.show() }}"),
        ),
        (
            "sure_by_reference",
            format!(
                "{LOG}mod a {{ pub trait A {{ fn show(&self) -> usize {{ vec![1].len() }} }} impl A for super::Log {{}} }}\n\
                 mod b {{ pub trait B: Sized {{ fn show(self) -> usize; }} impl<T: Into<u64>> B for T {{ fn show(self) -> usize {{ 1 }} }} }}\n\
                 impl From<Log> for u64 {{ fn from(_: Log) -> u64 {{ 1 }} }}\nuse a::A; use b::B;\n\
                 #[no_alloc] fn t(l: Log) -> usize {{ l.show() }}"
            ),
        ),
        (
            "blanket_on_std",
            "trait Tr { fn make(&self) -> Vec<u8>; }\n\
             impl<T> Tr for T { fn make(&self) -> Vec<u8> { vec![1] } }\n\
             #[no_alloc] fn t(l: u32) -> usize { l.make().len() }"
                .to_string(),
        ),
        (
            "supertrait_of_bound",
            format!(
                "{LOG}trait Base {{ fn make(&self) -> Vec<u8> {{ vec![1] }} }}\ntrait Sub: Base {{}}\n\
                 impl Base for Log {{}}\nimpl Sub for Log {{}}\n\
                 #[no_alloc] fn t<T: Sub>(l: &T) -> usize {{ l.make().len() }}"
            ),
        ),
        (
            "trait_first",
            "trait Tr { fn push(&self); }\nimpl Tr for Vec<u8> { fn push(&self) {} }\n\
             #[no_alloc] fn t(v: Vec<u8>) { v.push() }"
                .to_string(),
        ),
    ]);
    rejects(&[(
        "sure_and_unsure_in_body",
        "mod a { pub trait A { fn show(&self) -> usize { 1 } } }\n\
         mod b { pub trait B { fn show(&self) -> usize; } \
         impl<T: Into<u64>> B for T { fn show(&self) -> usize { vec![1].len() } } }\n\
         use a::A; use b::B;\n#[no_alloc] fn t() -> usize { struct S; impl A for S {} S.show() }"
            .to_string(),
    )]);
    finds_nothing_in(&[(
        "slices_unknown",
        format!(
            "trait Tr {{ fn twin(&self) -> usize; }}\n\
             impl Tr for [u8] {{ fn twin(&self) -> usize {{ 1 }} }}\n\
             impl Tr for [u16] {{ fn twin(&self) -> usize {{ vec![1].len() }} }}\n\
             #[no_alloc] fn t() -> usize {{ let all = [lost(), lost()]; all[..].twin() }}\n{LOST}"
        ),
    )]);
}

/// What a `Deref` leads to may be a `dyn Trait`, of which it is not known which `impl` is called.
#[test]
fn a_dyn_behind_a_deref_is_as_by_the_names() {
    accepts(&[
        (
            "deref_dyn",
            format!(
                "{READERS}struct Outer(Box<dyn Rd>);\n\
                 impl std::ops::Deref for Outer {{ type Target = dyn Rd; \
                 fn deref(&self) -> &(dyn Rd + 'static) {{ &*self.0 }} }}\n\
                 #[no_alloc] fn t(o: &Outer) -> usize {{ o.read() }}"
            ),
        ),
        (
            "body_deref_dyn_get",
            format!(
                "{READERS}#[no_alloc] fn t(o: &'static dyn Rd) -> usize {{ struct W(&'static dyn Rd); \
                 impl std::ops::Deref for W {{ type Target = dyn Rd; \
                 fn deref(&self) -> &(dyn Rd + 'static) {{ self.0 }} }} W(o).get() }}"
            ),
        ),
    ]);
    rejects(&[(
        "dyn_direct",
        format!("{READERS}#[no_alloc] fn t(o: &dyn Rd) -> usize {{ o.read() }}"),
    )]);
}

#[test]
fn a_path_through_a_type_without_a_name_leads_to_no_free_function() {
    accepts(&[
        (
            "dyn_path_beside_fn",
            "trait Tr { fn size(&self) -> usize { 1 } }\nimpl Tr for u8 {}\n\
             fn size(n: usize) -> usize { vec![n].len() }\n\
             #[no_alloc] fn t(x: &dyn Tr) -> usize { <dyn Tr>::size(x) }"
                .to_string(),
        ),
        (
            "tuple_path_beside_fn",
            "fn clone(n: usize) -> usize { vec![n].len() }\n\
             #[no_alloc] fn t(x: &(u8, u8)) -> (u8, u8) { <(u8, u8)>::clone(x) }"
                .to_string(),
        ),
    ]);
    rejects(&[
        (
            "slice_path",
            "#[no_alloc] fn t(s: &[u8]) -> usize { <[u8]>::to_vec(s).len() }".to_string(),
        ),
        (
            "slice_path_beside_fn",
            "fn to_vec(s: &[u8]) -> usize { s.len() }\n\
             #[no_alloc] fn t(s: &[u8]) -> usize { <[u8]>::to_vec(s).len() + to_vec(s) }"
                .to_string(),
        ),
        (
            "array_path",
            "fn to_vec(n: usize) -> usize { n }\n\
             #[no_alloc] fn t(s: &[u8; 2]) -> usize { <[u8]>::to_vec(s).len() + to_vec(1) }"
                .to_string(),
        ),
        (
            "ref_path_make",
            "struct Hand; trait Tr { fn make(&self) -> usize; }\n\
             impl Tr for &Hand { fn make(&self) -> usize { vec![1].len() } }\n\
             #[no_alloc] fn t(h: &Hand) -> usize { <&Hand>::make(&h) }"
                .to_string(),
        ),
        (
            "to_string_path",
            "#[no_alloc] fn t() -> usize { ToString::to_string(&1).len() }".to_string(),
        ),
    ]);
}

#[test]
fn a_call_of_an_operation_follows_the_body_that_its_effect_gives_it() {
    let put = "#[effect]\ntrait Store { fn put(&mut self, n: u64) -> usize { vec![n].len() } }\n";
    rejects(&[
        (
            "op_default",
            format!(
                "{put}#[no_alloc]\nfn t(n: u64) -> usize with {{ mut Store }} {{ Store::put(n) }}"
            ),
        ),
        (
            "op_default_of_param",
            format!(
                "{put}#[no_alloc]\nfn t<E: Store>(n: u64) -> usize with {{ mut E }} {{ E::put(n) }}"
            ),
        ),
        (
            "op_default_of_two",
            "#[effect]\ntrait One { fn put(&mut self, n: u64) -> usize { vec![n].len() } }\n\
             #[effect]\ntrait Two { fn other(&mut self); }\n\
             #[no_alloc]\nfn t<E: Two + One>(n: u64) -> usize with { mut E } { E::put(n) }"
                .to_string(),
        ),
        (
            "port_struct_op",
            "#[effect]\nstruct Clock;\nimpl Clock { fn now(&self) -> usize { vec![1].len() } }\n\
             #[no_alloc]\nfn t() -> usize with { Clock } { Clock::now() }"
                .to_string(),
        ),
        (
            "handler_direct",
            "#[effect]\ntrait Store { fn put(&self) -> usize; }\nstruct Pg;\n\
             impl Store for Pg { fn put(&self) -> usize { vec![1].len() } }\n\
             #[no_alloc]\nfn t(p: &Pg) -> usize with { Store } { p.put() }"
                .to_string(),
        ),
        // An operation without a body, by its name.
        (
            "op_named_push",
            "#[effect]\ntrait Store { fn push(&mut self, n: u64); }\n\
             #[no_alloc]\nfn t(n: u64) with { mut Store } { Store::push(n); }"
                .to_string(),
        ),
    ]);
    let pg = deref("Pg", "Inner");
    accepts(&[
        (
            "op_named_put",
            "#[effect]\ntrait Store { fn put(&mut self, n: u64); }\n\
             #[no_alloc]\nfn t(n: u64) with { mut Store } { Store::put(n); }"
                .to_string(),
        ),
        // A handler may put another body in the place of that of the supertrait.
        (
            "op_default_of_super",
            "#[effect]\ntrait Base { fn put(&mut self, n: u64) -> usize { vec![n].len() } }\n\
             #[effect]\ntrait Store: Base { fn other(&mut self); }\n\
             #[no_alloc]\nfn t(n: u64) -> usize with { mut Store } { Store::put(n) }"
                .to_string(),
        ),
        // The method of the handler comes before that of what it dereferences to.
        (
            "handler_default_op",
            format!(
                "#[effect]\ntrait Store {{ fn twice(&self) -> usize {{ 1 }} }}\n\
                 struct Inner; impl Inner {{ fn twice(&self) -> usize {{ vec![1].len() }} }}\n\
                 struct Pg(Inner);\nimpl Store for Pg {{}}\n{pg}\
                 #[no_alloc]\nfn t(p: &Pg) -> usize with {{ Store }} {{ p.twice() }}"
            ),
        ),
        (
            "extern_sort",
            "unsafe extern \"C\" { fn sort(n: i32) -> i32; }\n\
             #[no_alloc] fn t(n: i32) -> i32 with { Ffi } { unsafe { sort(n) } }"
                .to_string(),
        ),
        (
            "extern_abs",
            "unsafe extern \"C\" { fn abs(n: i32) -> i32; }\n\
             #[no_alloc] fn t(n: i32) -> i32 with { Ffi } { unsafe { abs(n) } }"
                .to_string(),
        ),
    ]);
}

/// A type, and what is known of its clone.
struct Cloned {
    ty: &'static str,
    /// The path of the type, without type arguments.
    path: &'static str,
    items: &'static str,
    allocates: bool,
}

/// Each way to write a clone, by its name: the statement, with `{T}` the type, `{P}` its path,
/// `{V}` the value and `{R}` a reference to it.
const WRITINGS: &[(&str, &str)] = &[
    ("method", "let _c: {T} = {V}.clone();"),
    ("by_type", "let _c: {T} = {P}::clone({R});"),
    ("by_trait", "let _c: {T} = Clone::clone({R});"),
    ("qualified", "let _c: {T} = <{T} as Clone>::clone({R});"),
    ("cloned", "let _c: Option<{T}> = Some({R}).cloned();"),
    (
        "passed_trait",
        "let _c: Option<{T}> = Some({R}).map(Clone::clone);",
    ),
    (
        "passed_type",
        "let _c: Option<{T}> = Some({R}).map({P}::clone);",
    ),
    (
        "passed_qualified",
        "let _c: Option<{T}> = Some({R}).map(<{T} as Clone>::clone);",
    ),
];

/// Where the value is: the name, the parameters, the value and a reference to it.
const RECEIVERS: &[(&str, &str, &str, &str)] = &[
    ("value", "x: {T}", "x", "&x"),
    ("reference", "x: &{T}", "x", "x"),
    ("field", "h: &Holds", "h.it", "&h.it"),
];

/// The statement of a writing for a type.
fn written(statement: &str, ty: &str, path: &str, value: &str, reference: &str) -> String {
    statement
        .replace("{V}", value)
        .replace("{R}", reference)
        .replace("{P}", path)
        .replace("{T}", ty)
}

/// A `Type::clone` of an `Option` does not tell what is in it.
fn is_told(cloned: &Cloned, writing: &str) -> bool {
    cloned.path != "Option" || !matches!(writing, "by_type" | "passed_type")
}

/// Checks a function for each writing and receiver, each with its statement put into `placed`.
fn check_writings(name: &str, cloned: &Cloned, items: &str, placed: fn(&str) -> String) {
    let Cloned { ty, path, .. } = cloned;
    let mut source = format!("{}{items}struct Holds {{ it: {ty} }}\n", cloned.items);
    let mut all = Vec::new();
    for (receiver, params, value, reference) in RECEIVERS {
        let params = params.replace("{T}", ty);
        for (writing, statement) in WRITINGS.iter().filter(|one| is_told(cloned, one.0)) {
            let statement = written(statement, ty, path, value, reference);
            let function = format!("t_{receiver}_{writing}");
            let body = placed(&statement);
            source.push_str(&format!(
                "#[no_alloc] fn {function}({params}) {{ {body} }}\n"
            ));
            all.push(function);
        }
    }
    let (passed, text) = check(&format!("{name}_{path}"), &source);
    if !cloned.allocates {
        assert!(passed, "{source}\n{text}");
        return;
    }
    let accepted: Vec<&String> = all
        .iter()
        .filter(|function| !text.contains(&format!("function `{function}` is marked")))
        .collect();
    assert!(accepted.is_empty(), "{accepted:?}\n{source}\n{text}");
}

fn types() -> [Cloned; 8] {
    let of = |ty, path, items, allocates| Cloned {
        ty,
        path,
        items,
        allocates,
    };
    [
        of("Label", "Label", LABEL, true),
        of("Small", "Small", SMALL, false),
        of("Hand", "Hand", HAND, true),
        of("Cheap", "Cheap", CHEAP, false),
        of("Vec<u8>", "Vec", "", true),
        of("Option<Label>", "Option", LABEL, true),
        of("Box<u8>", "Box", "", true),
        of("Rc<Vec<u8>>", "Rc", "use std::rc::Rc;\n", false),
    ]
}

#[test]
fn a_clone_means_the_same_however_it_is_written() {
    for cloned in &types() {
        check_writings("writings", cloned, "", |statement| statement.to_string());
    }
}

/// The code of a call that is nested too deeply is a text of its own, which is read with its types.
#[test]
fn a_clone_means_the_same_in_the_text_of_a_call() {
    let (open, close) = ("(".repeat(70), ")".repeat(70));
    let deep = format!("macro_rules! deep {{ ($e:expr) => {{ {open}$e{close} }}; }}\n");
    for cloned in &types() {
        check_writings("deep", cloned, &deep, |statement| {
            format!("deep!({{ {statement} }});")
        });
    }
}

#[test]
fn a_clone_of_a_type_of_a_body_means_the_same_however_it_is_written() {
    let mut source = LOST.to_string();
    let mut all = Vec::new();
    let declared = "#[derive(Clone)] struct W { text: String } let w = W { text: lost() };";
    for (receiver, bound, value, reference) in [
        ("value", "let x = w;", "x", "&x"),
        ("reference", "let x = &w;", "x", "x"),
        (
            "field",
            "struct Holds { it: W } let h = Holds { it: w };",
            "h.it",
            "&h.it",
        ),
    ] {
        // The type of a field of a type of the body is not inferred, so only a type that is written
        // tells what is cloned.
        let is_told = |writing: &str| {
            receiver != "field" || !matches!(writing, "method" | "cloned" | "passed_trait")
        };
        for (writing, statement) in WRITINGS.iter().filter(|one| is_told(one.0)) {
            let statement = written(statement, "W", "W", value, reference);
            let function = format!("t_{receiver}_{writing}");
            source.push_str(&format!(
                "#[no_alloc] fn {function}() {{ {declared} {bound} {statement} }}\n"
            ));
            all.push(function);
        }
    }
    let (_, text) = check("writings_of_body", &source);
    let accepted: Vec<&String> = all
        .iter()
        .filter(|function| !text.contains(&format!("function `{function}` is marked")))
        .collect();
    assert!(accepted.is_empty(), "{accepted:?}\n{source}\n{text}");
}

/// The rules of a call that cannot be expanded, and arguments that are no expressions, are not read
/// by the inference.
#[test]
fn a_call_that_the_inference_does_not_read_is_told_by_what_is_around_it() {
    let in_rules = |items: &str, call: &str| {
        format!(
            "{items}{LOST}macro_rules! m {{ (a) => {{ {call}; }}; }}\n#[no_alloc] fn t() {{ m!(b) }}"
        )
    };
    let in_tokens = |items: &str, ty: &str, call: &str| {
        format!("{items}#[no_alloc] fn t(l: &{ty}) {{ other::run!(; {call}); }}")
    };
    rejects(&[
        ("rules_label", in_rules(LABEL, "Label::clone(&lost())")),
        ("rules_vec", in_rules("", "Vec::<u8>::clone(&lost())")),
        ("tokens_label", in_tokens(LABEL, "Label", "Label::clone(l)")),
        ("tokens_box", in_tokens("", "Box<u8>", "Box::clone(l)")),
    ]);
    finds_nothing_in(&[
        ("rules_small", in_rules(SMALL, "Small::clone(&lost())")),
        (
            "rules_rc",
            in_rules("use std::rc::Rc;\n", "Rc::clone(&lost())"),
        ),
        ("tokens_small", in_tokens(SMALL, "Small", "Small::clone(l)")),
    ]);
}

/// The `X` of `<X as Trait>::name` is the one where the path is written: `Self` of an `impl`, a type
/// parameter, or a type of the body.
#[test]
fn the_type_that_a_path_through_a_trait_names_is_read_where_it_is_written() {
    let sizes = "trait Size { fn size(&self) -> usize; fn twice(&self) -> usize; }\n\
        struct Big; impl Size for Big { fn size(&self) -> usize { vec![1].len() } \
        fn twice(&self) -> usize { <Self as Size>::size(self) * 2 } }\n";
    let label = "#[derive(Clone)] struct Label { text: Option<Box<u8>> }";
    let hand = "struct Hand; impl Clone for Hand \
        { fn clone(&self) -> Self { let _ = vec![1]; Hand } }";
    let small = "struct Small; impl Size for Small { fn size(&self) -> usize { 1 } \
        fn twice(&self) -> usize { <Self as Size>::size(self) * 2 } }";
    rejects(&[
        (
            "qualified_self_clone",
            format!(
                "{HAND}impl Hand {{ #[no_alloc] fn t(&self) {{ let _c = <Self as Clone>::clone(self); }} }}"
            ),
        ),
        (
            "qualified_self_derived",
            format!(
                "{LABEL}impl Label {{ #[no_alloc] fn t(&self) {{ let _c = <Self as Clone>::clone(self); }} }}"
            ),
        ),
        (
            "qualified_self_method",
            format!("{sizes}#[no_alloc] fn t(x: &Big) -> usize {{ x.twice() }}"),
        ),
        (
            "qualified_body",
            format!(
                "#[no_alloc] fn t() {{ {label} let l = Label {{ text: None }}; let _c = <Label as Clone>::clone(&l); }}"
            ),
        ),
        (
            "qualified_param",
            format!("{HAND}#[no_alloc] fn t<T: Clone>(x: &T) -> T {{ <T as Clone>::clone(x) }}"),
        ),
    ]);
    accepts(&[
        (
            "qualified_self_other",
            format!("{sizes}{small}\n#[no_alloc] fn t(x: &Small) -> usize {{ x.twice() }}"),
        ),
        (
            "qualified_body_method",
            format!(
                "{sizes}#[no_alloc] fn t() -> usize {{ {small} <Small as Size>::size(&Small) }}"
            ),
        ),
    ]);
    // The code of the body is analyzed as its own.
    rejects(&[(
        "qualified_body_written",
        format!("#[no_alloc] fn t() {{ {hand} let _c = <Hand as Clone>::clone(&Hand); }}"),
    )]);
}
