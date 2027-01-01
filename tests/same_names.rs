//! Integration tests for types and traits of one name in different modules: a rule uses what holds
//! for the type that is declared where the value comes from. A line of a program ends with the
//! codes that are reported on it (`// E0201`); a line without them has no error.

use std::collections::BTreeSet;
use std::path::Path;
use std::process::Command;

fn check(name: &str, src: &str) {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("same_names")
        .join(name);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("main.rsfx"), src).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(&dir)
        .args(["--work-dir", "work", "check", "main.rsfx"])
        .output()
        .unwrap();
    let output = String::from_utf8([out.stdout, out.stderr].concat()).unwrap();
    let reported: BTreeSet<(usize, String)> = output
        .lines()
        .filter_map(|line| line.strip_prefix("error["))
        .map(|line| {
            let (code, rest) = line.split_once(']').unwrap();
            let at = rest.split(':').nth(1).unwrap().parse().unwrap();
            (at, code.to_string())
        })
        .collect();
    let expected: BTreeSet<(usize, String)> = src
        .lines()
        .enumerate()
        .filter_map(|(at, line)| Some((at + 1, line.rsplit_once("// ")?.1)))
        .flat_map(|(at, codes)| {
            codes
                .split_whitespace()
                .map(move |code| (at, code.to_string()))
        })
        .collect();
    assert_eq!(reported, expected, "{output}");
    assert_eq!(out.status.success(), expected.is_empty(), "{output}");
}

/// Two types of each name: those of `low` are linear, have an effect and allocate.
const TYPES: &str = "\
mod low {
    #[linear]
    pub struct Token { pub id: u32 }
    pub struct Log;
    impl Log { pub fn at(&self) -> u32 with { Clock } { let _ = std::time::Instant::now(); 1 } }
    pub struct Buf;
    impl Buf { pub fn len(&self) -> usize with {} { vec![1].len() } }
}
mod high {
    pub struct Token { pub id: u32 }
    pub struct Log;
    impl Log { pub fn at(&self) -> u32 with {} { 1 } }
    pub struct Buf;
    impl Buf { pub fn len(&self) -> usize with {} { 1 } }
}
";

const NAMES: [&str; 3] = ["Token", "Log", "Buf"];

/// The three rules on values of the types of both modules, each value reached by one route.
/// `item` declares what the route needs for a type, and `param` and `value` give the parameter of a
/// function and the value that it uses.
fn routes(
    name: &str,
    top: &str,
    item: impl Fn(&str, &str) -> String,
    param: impl Fn(&str, &str) -> String,
    value: impl Fn(&str, &str) -> String,
) {
    let mut src = format!("{TYPES}{top}\n");
    for side in ["low", "high"] {
        for ty in NAMES {
            src.push_str(&item(side, ty));
            src.push('\n');
        }
    }
    for side in ["low", "high"] {
        let code = |code: &str| match side {
            "low" => format!(" // {code}"),
            _ => String::new(),
        };
        let [linear, effect, alloc] = [("Token", "E0201"), ("Log", "E0101"), ("Buf", "E0404")]
            .map(|(ty, reported)| (param(side, ty), value(side, ty), code(reported)));
        let (params, of, mark) = linear;
        src.push_str(&format!(
            "fn linear_{side}({params}) with {{}} {{ let _v = {of}; }}{mark}\n"
        ));
        let (params, of, mark) = effect;
        src.push_str(&format!(
            "fn effect_{side}({params}) with {{}} {{ {of}.at(); }}{mark}\n"
        ));
        let (params, of, mark) = alloc;
        src.push_str(&format!(
            "#[no_alloc] fn alloc_{side}({params}) with {{}} {{ {of}.len(); }}{mark}\n"
        ));
    }
    src.push_str("fn main() {}\n");
    check(name, &src);
}

#[test]
fn a_type_keeps_its_place_through_a_use_under_another_name() {
    routes(
        "use_as",
        "",
        |side, ty| format!("use {side}::{ty} as {side}{ty};"),
        |side, ty| format!("v: {side}{ty}"),
        |_, _| "v".to_string(),
    );
}

#[test]
fn a_type_keeps_its_place_through_an_alias() {
    routes(
        "alias",
        "",
        |side, ty| format!("pub type {side}{ty} = {side}::{ty};"),
        |side, ty| format!("v: {side}{ty}"),
        |_, _| "v".to_string(),
    );
}

#[test]
fn a_type_keeps_its_place_through_the_path_of_an_alias() {
    let top = "mod holder {\n\
        pub type LowToken = crate::low::Token; pub type LowLog = crate::low::Log;\n\
        pub type LowBuf = crate::low::Buf; pub type HighToken = crate::high::Token;\n\
        pub type HighLog = crate::high::Log; pub type HighBuf = crate::high::Buf;\n\
        }";
    let of = |side: &str, ty: &str| {
        let side = if side == "low" { "Low" } else { "High" };
        format!("v: holder::{side}{ty}")
    };
    routes(
        "alias_path",
        top,
        |_, _| String::new(),
        of,
        |_, _| "v".to_string(),
    );
}

#[test]
fn a_type_keeps_its_place_through_a_field() {
    routes(
        "field",
        "",
        |side, ty| format!("pub struct {side}{ty} {{ pub v: {side}::{ty} }}"),
        |side, ty| format!("h: &'static {side}{ty}, o: {side}{ty}"),
        |_, _| "o.v".to_string(),
    );
}

#[test]
fn a_type_keeps_its_place_through_a_return_type() {
    routes(
        "ret",
        "",
        |side, ty| format!("fn make_{side}_{ty}() -> {side}::{ty} with {{}} {{ todo!() }}"),
        |_, _| String::new(),
        |side, ty| format!("make_{side}_{ty}()"),
    );
}

#[test]
fn a_type_keeps_its_place_through_an_associated_type() {
    routes(
        "associated",
        "pub trait Tr { type Out; }",
        |side, ty| {
            format!("pub struct {side}{ty}; impl Tr for {side}{ty} {{ type Out = {side}::{ty}; }}")
        },
        |side, ty| format!("v: <{side}{ty} as Tr>::Out"),
        |_, _| "v".to_string(),
    );
}

#[test]
fn structs_of_one_name_keep_their_own_fields() {
    let src = format!(
        "{TYPES}\
mod a {{ pub struct Holder {{ pub v: crate::low::Log }} }}
mod b {{ pub struct Holder {{ pub v: crate::high::Log }} }}
fn low_side(h: a::Holder) with {{}} {{ h.v.at(); }} // E0101
fn high_side(h: b::Holder) with {{}} {{ h.v.at(); }}
fn main() {{}}
"
    );
    check("same_holder", &src);
}

#[test]
fn the_path_of_an_alias_gives_the_arguments_of_its_target() {
    let src = format!(
        "{TYPES}\
pub struct Held<T>(pub T);
mod holder {{ pub type Many = crate::Held<crate::low::Token>; pub type Few = crate::Held<crate::high::Token>; }}
fn low_side(v: holder::Many) with {{}} {{ let _n = 0; }} // E0201
fn high_side(v: holder::Few) with {{}} {{ let _n = 0; }}
mod user {{
    use crate::holder::Many;
    fn imported(v: Many) with {{}} {{ let _n = 0; }} // E0201
}}
fn main() {{}}
"
    );
    check("alias_arguments", &src);
}

/// `Self` in an `impl` that is in another module than the type, which declares no type of that
/// name, or one of its own.
#[test]
fn self_has_the_place_of_the_type_of_the_impl() {
    let src = |module_of_impl: &str| {
        format!(
            "{TYPES}\
mod other {{ {module_of_impl}
    impl crate::low::Log {{ pub fn again(&self) -> Self with {{}} {{ todo!() }} }}
    impl crate::high::Log {{ pub fn same(&self) -> Self with {{}} {{ todo!() }} }}
}}
fn effect_low(v: low::Log) with {{}} {{ v.again().at(); }} // E0101
fn effect_high(v: high::Log) with {{}} {{ v.same().at(); }}
fn main() {{}}
"
        )
    };
    check("self_without", &src(""));
    check("self_with", &src("pub struct Log;"));
}

#[test]
fn dollar_crate_in_a_macro_keeps_the_place() {
    routes(
        "dollar_crate",
        "macro_rules! of { ($name:ident, $side:ident, $ty:ident) => { pub type $name = $crate::$side::$ty; }; }",
        |side, ty| format!("of!({side}{ty}, {side}, {ty});"),
        |side, ty| format!("v: {side}{ty}"),
        |_, _| "v".to_string(),
    );
}

const ALIASES: &str = "\
#[linear]
pub struct Token { pub id: u32 }
pub struct Plain { pub id: u32 }
mod holder {
    pub struct Token;
    pub type Wrap<T> = Option<T>;
    pub type Handler<T> = Box<dyn Fn(T)>;
    pub type Second<K, V> = (std::marker::PhantomData<K>, V);
    pub type Nested<T> = Wrap<Vec<T>>;
}
";

/// An alias gives its arguments, by name, to the places of its parameters in its target, whether
/// it is named by a path, through a `use` or in its own module.
#[test]
fn an_alias_puts_its_arguments_where_its_parameters_are() {
    let src = format!(
        "{ALIASES}\
mod by_path {{
    use crate::{{holder, Plain, Token}};
    fn param(x: holder::Wrap<Token>) {{}} // E0201
    fn plain(x: holder::Wrap<Plain>) {{}}
    fn unused(x: holder::Handler<Token>) {{}}
    fn first(x: holder::Second<Token, Plain>) {{}}
    fn second(x: holder::Second<Plain, Token>) {{}} // E0201
    fn nested(x: holder::Nested<Token>) {{}} // E0201
}}
mod by_use {{
    use crate::holder::{{Handler, Second, Wrap}};
    use crate::{{Plain, Token}};
    fn param(x: Wrap<Token>) {{}} // E0201
    fn unused(x: Handler<Token>) {{}}
    fn first(x: Second<Token, Plain>) {{}}
    fn second(x: Second<Plain, Token>) {{}} // E0201
}}
mod returned {{
    use crate::{{holder, Token}};
    fn make() -> holder::Wrap<Token> {{ None }}
    fn lost() {{ let _t = make(); }} // E0201
}}
mod field {{
    use crate::{{holder, Plain, Token}};
    struct Full {{ v: holder::Wrap<Token> }}
    struct Empty {{ v: holder::Wrap<Plain> }}
    fn full(x: Full) {{}} // E0201
    fn empty(x: Empty) {{}}
}}
type Near<T> = Option<T>;
fn near(x: Near<Token>) {{}} // E0201
fn main() {{}}
"
    );
    check("alias_params", &src);
}

/// The arguments of an alias that a path names are those of the module that writes them.
#[test]
fn the_arguments_of_an_alias_are_resolved_where_they_are_written() {
    let src = "\
mod holder {
    #[linear]
    pub struct Token { pub id: u32 }
    pub struct Log;
    impl Log { pub fn at(&self) -> u32 with { Clock } { let _ = std::time::Instant::now(); 1 } }
    pub type Wrap<T> = Box<T>;
}
mod user {
    pub struct Token;
    pub struct Log;
    impl Log { pub fn at(&self) -> u32 with {} { 1 } }
    fn token(x: super::holder::Wrap<Token>) {}
    fn log(x: super::holder::Wrap<Log>) -> u32 with {} { x.at() }
    fn other(x: super::holder::Wrap<crate::holder::Log>) -> u32 with {} { x.at() } // E0101
}
fn main() {}
";
    check("alias_argument_module", src);
}

#[test]
fn an_impl_for_the_path_of_an_alias_belongs_to_its_target() {
    let src = "\
mod m {
    pub struct Own;
    pub type Text = String;
    pub type Mine = Own;
    pub type Boxed = Box<Own>;
}
trait Tr { fn at(&self) -> usize; }
impl Tr for m::Text { fn at(&self) -> usize { vec![1].len() } }
impl Tr for m::Mine { fn at(&self) -> usize { vec![1].len() } }
#[no_alloc]
fn text(l: &m::Text) -> usize { l.at() } // E0404
#[no_alloc]
fn mine(l: &m::Own) -> usize { l.at() } // E0404
fn main() {}
";
    check("impl_alias_path", src);
    let src = "\
mod m { pub struct Own; pub type Boxed = Box<Own>; }
trait Tr { fn at(&self) -> usize; }
impl Tr for m::Boxed { fn at(&self) -> usize { vec![1].len() } }
#[no_alloc]
fn boxed(l: &m::Boxed) -> usize { l.at() } // E0404
fn main() {}
";
    check("impl_alias_box", src);
}

#[test]
fn an_associated_type_is_that_of_the_trait_that_is_named() {
    let src = "\
#[linear]
pub struct Token { pub id: u32 }
struct A;
struct B<T>(T);
trait First { type Out; }
trait Second { type Out; }
trait Of<X> { type Out; }
impl First for A { type Out = u8; }
impl Second for A { type Out = Token; }
impl Of<u8> for A { type Out = u8; }
impl Of<u16> for A { type Out = Token; }
impl<T> First for B<T> { type Out = T; }
fn first(x: <A as First>::Out) {}
fn second(x: <A as Second>::Out) {} // E0201
fn small(x: <A as Of<u8>>::Out) {}
fn large(x: <A as Of<u16>>::Out) {} // E0201
fn held(x: <B<Token> as First>::Out) {} // E0201
fn free(x: <B<u8> as First>::Out) {}
fn main() {}
";
    check("associated_trait", src);
}

/// An `impl` for any type is not followed, and no other `impl` with its name is taken for it.
#[test]
fn an_associated_type_of_an_impl_for_any_type_is_not_known() {
    let src = "\
#[linear]
pub struct Token { pub id: u32 }
struct A;
trait First { type Out; }
trait Second { type Out; }
impl<X> First for X { type Out = u8; }
impl Second for A { type Out = Token; }
fn first(x: <A as First>::Out) {}
trait Third: First { fn third(&self, x: Self::Out); }
impl Third for A { fn third(&self, x: Self::Out) {} }
fn main() {}
";
    check("associated_blanket", src);
}

#[test]
fn an_impl_for_a_type_under_another_name_belongs_to_the_type() {
    let src = "\
mod low { pub struct T; }
mod high { pub struct T; }
mod by_use { use crate::low::T as Renamed; impl Renamed { pub fn one(&self) with { Clock } { let _ = std::time::Instant::now(); } } }
mod by_alias { pub type Alias = crate::low::T; impl Alias { pub fn two(&self) with { Clock } { let _ = std::time::Instant::now(); } } }
fn one(v: low::T) with {} { v.one(); } // E0101
fn two(v: low::T) with {} { v.two(); } // E0101
fn main() {}
";
    check("impl_renamed", src);
}

const ISSUE: &str = "\
mod low {
    #[linear]
    pub struct Token { pub id: u32 }
    pub struct Log;
    impl Log { pub fn at(&self) -> u32 with { Clock } { let _ = std::time::Instant::now(); 1 } }
    pub struct Buffer;
    impl Buffer { pub fn len(&self) -> usize with {} { vec![1].len() } }
}
mod high {
    pub struct Token { pub id: u32 }
    pub struct Log;
    impl Log { pub fn at(&self) -> u32 with {} { 1 } }
    pub struct Buffer;
    impl Buffer { pub fn len(&self) -> usize with {} { 1 } }
}
mod parse {
    pub struct Result;
    impl Result { pub fn ok(self) -> u32 with {} { 1 } }
}
";

#[test]
fn each_type_has_only_its_own_properties() {
    let src = format!(
        "{ISSUE}\
fn not_linear(token: high::Token) -> u32 with {{}} {{ 1 }}
fn no_effect(log: &high::Log) -> u32 with {{}} {{ log.at() }}
fn by_path(log: &high::Log) -> u32 with {{}} {{ high::Log::at(log) }}
#[no_alloc]
fn no_allocation(buffer: &high::Buffer) -> usize with {{}} {{ buffer.len() }}
#[no_swallow]
fn no_error(result: parse::Result) -> u32 with {{}} {{ result.ok() }}
fn main() {{}}
"
    );
    check("issue_high", &src);
    let src = format!(
        "{ISSUE}\
fn not_linear(token: low::Token) -> u32 with {{}} {{ 1 }} // E0201
fn no_effect(log: &low::Log) -> u32 with {{}} {{ log.at() }} // E0101
fn by_path(log: &low::Log) -> u32 with {{}} {{ low::Log::at(log) }} // E0101
#[no_alloc]
fn no_allocation(buffer: &low::Buffer) -> usize with {{}} {{ buffer.len() }} // E0404
fn main() {{}}
"
    );
    check("issue_low", &src);
}

#[test]
fn types_of_the_program_with_names_of_the_standard_library_do_not_hide_it() {
    let src = "\
mod own {
    pub struct Result; pub struct Option; pub struct File; pub struct Vec; pub struct String;
}
#[no_swallow]
fn swallows(r: std::result::Result<u32, ()>) -> std::option::Option<u32> with {} { r.ok() } // E0408
#[no_swallow]
fn prelude(r: Result<u32, ()>) -> u32 with {} { r.unwrap_or(0) } // E0408
fn syncs(f: &std::fs::File) with {} { let _r = f.sync_all(); } // E0101
#[no_alloc]
fn clones(v: &Vec<u32>) with {} { let _c = v.clone(); } // E0404
#[no_alloc]
fn copies(s: &String) with {} { let _c = s.clone(); } // E0404
fn main() {}
";
    check("std_own", src);
}

#[test]
fn a_type_or_trait_with_the_name_of_an_effect_is_not_the_effect() {
    let src = "\
mod a { #[effect] pub trait Log { fn put(&self); } }
mod b { pub trait Log { fn put(&self) -> u32; } pub struct Sink; impl Log for Sink { fn put(&self) -> u32 { 1 } } }
mod c { pub struct Log; impl Log { pub fn put(&self) with {} {} } }
fn bound(x: &(impl std::fmt::Debug + b::Log)) -> u32 with {} { x.put() }
fn object(x: &dyn b::Log) -> u32 with {} { x.put() }
fn generic<S: b::Log>(x: &S) -> u32 with {} { x.put() }
fn implemented(x: b::Sink) -> u32 with {} { use b::Log; x.put() }
fn plain(x: &c::Log) with {} { x.put() }
fn effect(x: &dyn a::Log) with {} { x.put() } // E0101
fn main() {}
";
    check("effect_name", src);
}

#[test]
fn a_type_parameter_or_associated_type_is_not_taken_for_a_type_of_its_name() {
    let src = "\
#[linear]
pub struct Item { pub id: u32 }
pub struct Held<Item>(pub Item);
impl<Item> Held<Item> { pub fn get(self) -> Item with {} { self.0 } }
pub trait Has { type Item; }
fn parameter<Item>(x: Item) with {} { let _n = 0; }
fn returned<Item: Default>() with {} { let _v: Item = Item::default(); }
fn field(h: Held<u32>) with {} { let _v = h.0; }
fn method(h: Held<u32>) with {} { let _v = h.get(); }
fn associated<H: Has>(x: H::Item) with {} { let _n = 0; }
fn real(x: Item) with {} { let _n = 0; } // E0201
fn held(h: Held<Item>) with {} { let _n = 0; } // E0201
fn main() {}
";
    check("type_parameter", src);
}

/// The return types of the candidates are of one shape, and of different places.
#[test]
fn candidates_whose_return_types_differ_only_in_place_are_one() {
    let src = "\
mod a { pub struct Buf; impl Buf { pub fn size(&self) -> usize with {} { 1 } } }
mod b { pub struct Buf; impl Buf { pub fn size(&self) -> usize with {} { 2 } } }
struct Other;
impl Other { fn size(&self) -> usize with {} { vec![1].len() } }
struct W<T>(T);
impl W<u8> { fn get(&self) -> a::Buf with {} { a::Buf } }
impl W<u16> { fn get(&self) -> b::Buf with {} { b::Buf } }
#[no_alloc]
fn f(w: &W<u8>) -> usize with {} { w.get().size() }
fn main() {}
";
    check("common_return", src);
}

/// Candidates that are called alike are one, whatever the place of their return types.
#[test]
fn candidates_with_effects_whose_return_types_differ_only_in_place_are_one() {
    let src = "\
mod a { pub struct Buf; }
mod b { pub struct Buf; }
struct W<T>(T);
impl W<u8> { fn get(&self) -> a::Buf with { Clock } { let _ = std::time::Instant::now(); a::Buf } }
impl W<u16> { fn get(&self) -> b::Buf with { Clock } { let _ = std::time::Instant::now(); b::Buf } }
fn f(w: &W<u8>) with { Clock } { let _b = w.get(); }
fn main() {}
";
    check("alike_with_effects", src);
}

/// Neither order of the declarations decides.
#[test]
fn the_order_of_the_candidates_does_not_decide() {
    let src = |first: &str, second: &str| {
        format!(
            "\
mod low {{ #[linear] pub struct Token {{ pub id: u32 }} }}
mod high {{ pub struct Token {{ pub id: u32 }} }}
struct W<T>(T);
{first}
{second}
fn f(w: &W<u8>) with {{}} {{ w.get(); }}
fn main() {{}}
"
        )
    };
    let low = "impl W<u8> { fn get(&self) -> low::Token with {} { low::Token { id: 1 } } }";
    let high = "impl W<u16> { fn get(&self) -> high::Token with {} { high::Token { id: 1 } } }";
    check("choose_low_first", &src(low, high));
    check("choose_high_first", &src(high, low));
}

#[test]
fn two_declarations_of_an_effect_under_cfg_may_write_a_return_type_in_two_ways() {
    let src = "\
#[cfg(unix)]
mod a { #[effect] pub trait Store { fn load(&self) -> Result<u32, ()>; } }
#[cfg(not(unix))]
mod a { #[effect] pub trait Store { fn load(&self) -> std::result::Result<u32, ()>; } }
fn main() {}
";
    check("cfg_effect", src);
}

/// An associated type that is not known is no reason to look a method up by its name alone.
#[test]
fn an_associated_type_of_a_supertrait_is_followed() {
    let src = "\
mod low { pub struct Buf; impl Buf { pub fn len(&self) -> usize with {} { vec![1].len() } } }
mod high { pub struct Buf; impl Buf { pub fn len(&self) -> usize with {} { 1 } } }
pub trait Super { type Out; }
pub trait Sub: Super { fn out(&self) -> Self::Out; }
pub struct Of; pub struct Held;
impl Super for Of { type Out = high::Buf; }
impl Sub for Of { fn out(&self) -> Self::Out { todo!() } }
impl Super for Held { type Out = low::Buf; }
impl Sub for Held { fn out(&self) -> Self::Out { todo!() } }
#[no_alloc]
fn high_side(h: Of) with {} { let v = h.out(); v.len(); }
#[no_alloc]
fn low_side(h: Held) with {} { let v = h.out(); v.len(); } // E0404
fn main() {}
";
    check("supertrait", src);
}
