//! Integration tests for `#[deps(..)]`: which paths resolve to a module that is not listed
//! (`E0402`), and which are allowed.

use std::path::{Path, PathBuf};
use std::process::Command;

fn write_files(name: &str, files: &[(&str, &str)]) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("deps")
        .join(name);
    std::fs::create_dir_all(&dir).unwrap();
    for (rel, text) in files {
        let path = dir.join(rel);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
    dir
}

fn rsfx(dir: &Path, args: &[&str]) -> (bool, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_rsfx"))
        .current_dir(dir)
        .args(["--work-dir", "work"])
        .args(args)
        .output()
        .unwrap();
    let text = [out.stdout, out.stderr].concat();
    (out.status.success(), String::from_utf8(text).unwrap())
}

/// Returns the sorted line numbers of the diagnostics in `output` with this code.
fn lines_with_code(output: &str, code: &str) -> Vec<usize> {
    let mut lines: Vec<usize> = output
        .lines()
        .filter(|line| line.contains(&format!("[{code}]")))
        .map(|line| line.split(':').nth(1).unwrap().parse().unwrap())
        .collect();
    lines.sort_unstable();
    lines
}

/// Returns the numbers of the lines of `src` that end with `// SAID`.
fn marked_lines(src: &str) -> Vec<usize> {
    let lines = src.lines().enumerate();
    lines
        .filter(|(_, line)| line.trim_end().ends_with("// SAID"))
        .map(|(at, _)| at + 1)
        .collect()
}

/// Checks `src`: exactly its marked lines report `E0402`, and with no marked line it is accepted.
fn check(name: &str, src: &str) -> String {
    let dir = write_files(name, &[("main.rsfx", src)]);
    let (ok, output) = rsfx(&dir, &["check", "main.rsfx"]);
    assert_eq!(
        lines_with_code(&output, "E0402"),
        marked_lines(src),
        "{output}"
    );
    assert_eq!(ok, marked_lines(src).is_empty(), "{output}");
    output
}

/// Asserts that the output contains each of these messages.
fn assert_contains_messages(output: &str, messages: &[&str]) {
    for message in messages {
        assert!(
            output.contains(message),
            "missing message: {message}\n{output}"
        );
    }
}

const PATH_POSITIONS: &str = r#"
mod low {
    pub struct T;
    pub struct U;
    pub const N: u8 = 1;
    pub trait Q {}
    pub fn f() {}
    pub fn g() {}
    #[effect]
    pub trait Port { fn g(&self); }
    pub type A = { Port };
}

mod mid {
    pub fn f() {}
}

macro_rules! item {
    ($($t:tt)*) => {};
}

#[deps(mid)]
mod app {
    use crate::low::T; // SAID
    use crate::low::A; // SAID
    use crate::{mid, low::N}; // SAID
    pub(crate) use crate::low::Q; // SAID
    use crate::{
        low::U, // SAID
        mid::f as other,
    };

    pub fn argument(t: crate::low::T) {} // SAID
    pub fn parent(t: super::low::T) {} // SAID
    pub fn returns() -> Option<crate::low::T> { None } // SAID
    pub fn bound<X: crate::low::Q>(x: X) {} // SAID
    pub fn clause<X>(x: X) where X: crate::low::Q {} // SAID
    pub fn contract(n: u8) requires n > crate::low::N {} // SAID
    pub fn body() { crate::low::f(); } // SAID
    pub struct Field { pub t: crate::low::T } // SAID
    pub enum Variant { V(crate::low::T) } // SAID
    pub type Alias = crate::low::T; // SAID
    pub const M: u8 = crate::low::N; // SAID
    pub static S: u8 = crate::low::N; // SAID
    impl crate::low::Q for Field {} // SAID
    impl Field {
        pub fn argument(&self, t: crate::low::T) {} // SAID
        pub fn body(&self) { crate::low::f(); } // SAID
    }
    pub type Both = { crate::low::A }; // SAID
    pub fn by_path() with crate::low::A {} // SAID
    pub fn by_name() with { A } {}
    #[effect]
    pub trait Own {
        fn plain(&self);
        fn by_name(&self) with { A };
        fn by_path(&self) with crate::low::A; // SAID
        fn in_braces(&self) with { crate::low::A }; // SAID
    }

    pub fn used_in_body() {
        use crate::low::f; // SAID
        f();
        f();
        f();
    }

    pub fn many() {
        use crate::low::{ // SAID
            T,
            U,
        };
    }

    macro_rules! direct {
        () => {
            crate::low::f() // SAID
        };
    }
    macro_rules! bring {
        () => {
            use crate::low::{f, g}; // SAID
            use crate::low::*; // SAID
            use crate::{low::f as h}; // SAID
        };
    }
    item! {
        use crate::low::f; // SAID
    }

    pub fn printed() {
        println!("{}", crate::low::N); // SAID
        let _ = matches!(1u8, crate::low::N); // SAID
    }

    pub fn not_said() {
        quote! { crate::low::f() };
        ::low::f();
        let _ = "crate::low::f"; /* crate::low::f */
    }
}

fn main() {}
"#;

#[test]
fn a_path_in_every_position_is_checked() {
    let output = check("every", PATH_POSITIONS);
    assert_contains_messages(
        &output,
        &[
            "module `app` imports forbidden module `low` (not listed in `#[deps(...)]`)",
            "module `app` references forbidden module `low` (not listed in `#[deps(...)]`)",
        ],
    );
}

const MULTILINE_HEADERS: &str = r#"
mod low {
    pub struct T;
    pub trait Q {}
}

#[deps()]
mod app {
    pub fn head<
        X: crate::low::Q, // SAID
    >(
        x: X,
        t: crate::low::T, // SAID
    ) -> Option<crate::low::T> // SAID
    where
        X: crate::low::Q, // SAID
    {
        None
    }

    pub fn apart<X>(x: X)
    where
        X: crate::low::Q, // SAID
    {
    }

    pub fn behind_with() -> u8
    with { Console }
    where
        u8: crate::low::Q, // SAID
    {
        1
    }

    pub struct S<X>(X);

    impl<X> S<X> /* one
        two */
    where
        X: crate::low::Q, // SAID
    {
    }

    impl<X> S<X> // one
    where
        X: crate::low::Q, // SAID
    {
    }
}

fn main() {}
"#;

#[test]
fn a_path_in_a_multiline_header_is_reported_at_its_line() {
    check("heads", MULTILINE_HEADERS);
}

const ENCLOSING_USES: &str = r#"
mod low {
    pub struct T;
    pub const LIMIT: u8 = 1;
    pub fn f() {}
    pub fn g() {}
}

use low::LIMIT;
pub use low::f;

mod face {
    pub use crate::low::g;
}

#[deps(face)]
mod app {
    use super::*;

    pub fn listed() {
        crate::face::g();
    }

    pub fn by_the_root() {
        crate::f(); // SAID
    }

    pub fn by_a_glob(t: low::T) { // SAID
        f(); // SAID
    }

    pub fn in_a_pattern(n: u8) -> u8 {
        match n {
            LIMIT => 1, // SAID
            _ => 0,
        }
    }

    pub fn beside_a_value(
        low: low::T, // SAID
    ) {
        let _ = low;
        low::f(); // SAID
    }

    pub mod brought {
        use crate::f; // SAID

        pub fn run() {
            f();
            f();
        }
    }
}

#[deps()]
mod late {
    pub fn run() {
        use super::*;
        low::f(); // SAID
    }
}

fn main() {}
"#;

#[test]
fn uses_of_enclosing_modules_are_resolved() {
    let output = check("around", ENCLOSING_USES);
    assert_contains_messages(
        &output,
        &[
            "module `app` references forbidden module `low`, which `crate::f` resolves to (not listed in `#[deps(...)]`)",
            "module `app` references forbidden module `low`, which `f` resolves to (not listed in `#[deps(...)]`)",
            "module `app` references forbidden module `low`, which `LIMIT` resolves to (not listed in `#[deps(...)]`)",
            "module `app` references forbidden module `low` (not listed in `#[deps(...)]`)",
            "module `brought` imports forbidden module `low`, which `crate::f` resolves to (not listed in `#[deps(...)]` of `app`)",
        ],
    );
}

#[test]
fn an_alias_of_an_ancestor_module_does_not_bypass_the_list() {
    const LOW: &str = "mod low {\n    pub struct T;\n    pub fn f() {}\n}\n\n";
    const OUT: &str = "mod out {\n    pub mod low { pub fn f() {} }\n\n";
    for (name, before, app) in [
        (
            "way-super",
            LOW,
            r#"#[deps()]
mod app {
    use super as s;
    pub fn a() { s::low::f(); } // SAID
}
"#,
        ),
        (
            "way-crate",
            LOW,
            r#"#[deps()]
mod app {
    use crate as c;
    pub fn a(_: c::low::T) {} // SAID
}
"#,
        ),
        (
            "way-self",
            LOW,
            r#"#[deps()]
mod app {
    use crate::{self as c};
    pub fn a() { c::low::f(); } // SAID
}
"#,
        ),
        (
            "way-use",
            LOW,
            r#"#[deps()]
mod app {
    use super as s;
    use s::low::f; // SAID
    pub fn a() { f(); }
}
"#,
        ),
        (
            "way-around",
            OUT,
            r#"    #[deps()]
    pub mod app {
        use crate::out;
        pub fn a() { out::low::f(); } // SAID
    }
}
"#,
        ),
        (
            "way-body",
            OUT,
            r#"    #[deps()]
    pub mod app {
        pub fn a() {
            use crate::out;
            out::low::f(); // SAID
        }
    }
}
"#,
        ),
        (
            "way-inside",
            OUT,
            r#"    #[deps()]
    pub mod app {
        use crate::out;
        pub mod inner {
            pub fn a() { super::out::low::f(); } // SAID
        }
    }
}
"#,
        ),
        // One `use` in a body starts with a name that another one imports.
        (
            "way-uses",
            LOW,
            r#"#[deps()]
mod app {
    pub fn a() {
        use crate as c;
        use c::low::f; // SAID
        f();
        c::low::f(); // SAID
    }
}
"#,
        ),
        // The `low` at the start of the `use` is the module, which the glob imports.
        (
            "way-itself",
            "mod low {\n    pub fn low() {}\n    pub fn f() {}\n}\n\n",
            r#"#[deps()]
mod app {
    use super::*;
    use low::low; // SAID
    pub fn a() { low(); }
    pub fn b() { low::f(); } // SAID
}
"#,
        ),
        (
            "way-itself-body",
            "mod low {\n    pub fn low() {}\n    pub fn f() {}\n}\n\n",
            r#"#[deps()]
mod app {
    use super::*;
    pub fn a() {
        use low::low; // SAID
        low();
        low::f(); // SAID
    }
}
"#,
        ),
        (
            "way-itself-glob",
            "mod low {\n    pub fn low() {}\n    pub fn f() {}\n}\n\n",
            r#"#[deps()]
mod app {
    use super::*;
    pub fn a() {
        use low::low; // SAID
        use low::*; // SAID
        low();
        f();
    }
}
"#,
        ),
    ] {
        check(name, &[before, app, "\nfn main() {}\n"].concat());
    }
}

const IMPORTED: &str = r#"
mod low {
    pub struct T;
    pub fn f() {}
    pub fn g() {}
}

macro_rules! passes {
    ($($t:tt)*) => {};
}

#[deps()]
mod by_glob {
    use crate::low::*; // SAID

    pub fn a(_: T) {
        f();
        g();
    }
}

#[deps()]
mod by_name {
    use crate::{
        low::f, // SAID
        low::g,
    };

    pub fn a() {
        f();
        g();
    }

    pub fn quoted() {
        passes!(x => quote!(crate::low::f()));
    }
}

fn main() {}
"#;

#[test]
fn a_forbidden_import_is_reported_once_at_the_use() {
    check("once", IMPORTED);
}

const SHADOWING: &str = r#"
mod low {
    pub struct Item;
    pub const LIMIT: u8 = 1;
    pub fn f() {}
    #[effect]
    pub trait Port { fn g(&self); }
}

mod mid {
    pub fn f() {}
}

use low::f;
use low::Item;
use low::LIMIT;
use low::Port;

struct M;
impl Port for M { fn g(&self) {} }

#[deps(mid)]
mod app {
    use super::*;

    pub fn arm(x: Option<u8>) {
        match x {
            Some(f) => { let _ = f; }
            None => f(), // SAID
        }
    }

    pub fn if_let(x: Option<u8>) {
        if let Some(f) = x { let _ = f; }
        f(); // SAID
    }

    pub fn value() {
        let f = f(); // SAID
        let _ = f;
    }

    pub fn name_of_an_effect() {
        using Port = M;
        let _ = 1;
    }

    pub fn function_and_module() {
        fn low() {}
        low();
        low::f(); // SAID
    }

    pub fn item_of_a_block() {
        {
            f();
            fn f() {}
            fn g() { f(); }
            g();
        }
        f(); // SAID
    }

    pub fn use_of_a_block() {
        {
            use crate::mid::f;
            f();
        }
        f(); // SAID
    }

    pub fn constant_of_a_body(n: u8) -> bool {
        const LIMIT: u8 = 2;
        matches!(n, LIMIT)
    }

    pub trait Holds {
        type Of<Item>: Into<Option<Item>>;
    }

    pub struct Page;
    impl Holds for Page {
        type Of<Item> = Option<Item>;
    }
}

fn main() {}
"#;

#[test]
fn a_local_binding_shadows_only_within_its_scope() {
    check("bound", SHADOWING);
}

const RAW: &str = r#"
mod low { pub fn f() {} }
mod r#deep { pub fn f() {} }
mod r#match { pub fn f() {} }

#[deps(r#match)]
mod app {
    pub fn a() { crate::r#low::f(); } // SAID
    pub fn b() { crate::deep::f(); } // SAID
    pub fn c() { crate::r#match::f(); }
}

#[deps(r#low, deep)]
mod listed {
    pub fn a() { crate::r#low::f(); }
    pub fn b() { crate::low::f(); }
    pub fn c() { crate::r#deep::f(); }
    pub fn d() { crate::r#match::f(); } // SAID
}

fn main() {}
"#;

#[test]
fn a_raw_identifier_matches_the_plain_one() {
    check("raw", RAW);
}

const ALLOWED: &str = r#"
mod low {
    pub fn f() {}
}

mod face {
    pub use crate::low::f;
}

#[deps(face)]
mod app {
    extern crate alloc;
    use alloc::vec::Vec;
    use std::collections::BTreeMap;

    pub mod inner {
        pub fn g() {
            crate::app::other::h();
        }
    }

    pub mod other {
        pub fn h() {}
    }

    /// Not `crate::low::f`.
    pub fn a() -> &'static str {
        /* crate::low::f */
        // crate::low::f
        crate::face::f();
        crate::app::inner::g();
        ::std::mem::drop(1u8);
        let _ = stringify!(crate::low::f());
        let _: Vec<BTreeMap<u8, u8>> = Vec::new();
        "crate::low::f"
    }
}

mod out {
    pub fn f() {}

    pub mod low {
        pub fn h() {}
    }

    #[deps(low)]
    pub mod app {
        pub fn a() {
            crate::out::f();
            crate::out::low::h();
            super::low::h();
            super::f();
        }
    }
}

fn main() {}
"#;

#[test]
fn allowed_paths_and_non_paths_are_not_reported() {
    check("free", ALLOWED);
}

const LOCAL_NAMES: &str = r#"
mod low {
    pub struct Item;
    pub struct Id;
    pub fn f() {}
}

use low::f;
use low::Item;
pub type Id = low::Id;
pub type Maybe = Option<low::Id>;

#[deps()]
mod app {
    use super::*;

    pub fn local() -> u8 {
        let f = 1;
        f
    }

    pub fn param(f: u8) -> u8 {
        f
    }

    pub fn closure() -> u8 {
        Some(1u8).map(|f| f).unwrap_or(0)
    }

    pub fn type_param<Item>(item: Item) -> Item {
        item
    }

    pub fn item_of_a_body() {
        fn f() {}
        f();
    }

    pub struct Page<Item> { pub one: Item }
    pub enum Slot<Item> { Full(Item) }
    pub trait Holds<Item> { fn one(&self) -> Item; }
    pub type Many<Item> = Option<Item>;

    pub fn aliases(_: crate::Id, _: crate::Maybe) {}
}

fn main() {}
"#;

#[test]
fn local_names_that_shadow_imports_are_not_reported() {
    check("own", LOCAL_NAMES);
}

const GLOBS: &str = r#"
mod low {
    pub mod kinds {
        pub struct Kind;
    }
    pub enum Way { Few }
}

use low::kinds::*;
use low::Way::*;

#[deps()]
mod app {
    use super::*;

    pub fn plain(n: u8) -> Option<u8> {
        Some(n)
    }

    pub fn kind(_: Kind) {} // SAID

    pub fn way() {
        let _ = Few; // SAID
    }
}

fn main() {}
"#;

const PRIVATE: &str = r#"
mod low {
    use std::io::Result;
    fn private() {}
    const HIDDEN: u8 = 1;
    pub fn shown() {}
}

use low::*;

#[deps()]
mod app {
    use super::*;

    pub fn a(r: Result<u8, u8>) -> Result<u8, u8> {
        r
    }

    pub fn b() -> u8 {
        private();
        HIDDEN
    }

    pub fn c() {
        shown(); // SAID
    }
}

fn main() {}
"#;

#[test]
fn a_glob_imports_only_visible_items() {
    check("globs", GLOBS);
    check("private", PRIVATE);
}

const NAMES: &str = r#"
mod x {
    pub mod low { pub fn f() {} }
    pub mod app { pub fn f() {} }
}

mod low {}

mod out {
    pub mod low { pub fn f() {} }

    #[deps()]
    pub mod app {
        pub fn a() { crate::out::low::f(); } // SAID
    }
}

#[deps(low)]
mod app {
    use crate::x::app::f; // SAID

    pub fn a() { crate::x::low::f(); } // SAID
}

fn main() {}
"#;

#[test]
fn the_list_names_a_module_by_its_last_path_segment() {
    let output = check("names", NAMES);
    assert_contains_messages(
        &output,
        &[
            "module `app` imports forbidden module `x` (not listed in `#[deps(...)]`)",
            "module `app` references forbidden module `x` (not listed in `#[deps(...)]`)",
            "module `app` references forbidden module `out::low` (not listed in `#[deps(...)]`; list it as `low`)",
        ],
    );
    // Listed as the diagnostic suggests, the module is allowed.
    check(
        "names-listed",
        "mod out {\n    pub mod low { pub fn f() {} }\n\n    #[deps(low)]\n    pub mod app {\n        pub fn a() { crate::out::low::f(); }\n    }\n}\n\nfn main() {}\n",
    );
}

const NESTED: &str = r#"
mod low { pub fn f() {} }
mod mid { pub fn f() {} }

#[deps(low)]
mod app {
    pub fn a() { crate::low::f(); }
    pub fn b() { crate::mid::f(); } // SAID

    pub mod kept {
        pub fn a() { crate::low::f(); }
        pub fn b() { crate::mid::f(); } // SAID
    }

    #[deps(mid)]
    pub mod own {
        pub fn a() { crate::mid::f(); } // SAID
        pub fn b() { crate::low::f(); } // SAID
    }
}

fn main() {}
"#;

#[test]
fn a_nested_module_obeys_its_own_list_and_the_enclosing_ones() {
    let output = check("inside", NESTED);
    assert_contains_messages(
        &output,
        &[
            "module `own` references forbidden module `mid` (not listed in `#[deps(...)]` of `app`)",
            "module `own` references forbidden module `low` (not listed in `#[deps(...)]`)",
        ],
    );
}

const WIDENED: &str = r#"
mod low {
    pub fn f() {}
}

#[deps()]
mod app {
    #[deps(low)]
    pub mod inner {
        pub use crate::low::f; // SAID
    }

    pub fn a() {
        inner::f();
    }
}

fn main() {
    app::a();
}
"#;

const NARROWED: &str = r#"
mod low { pub fn f() {} }
mod mid { pub fn f() {} }

#[deps(low, mid)]
mod app {
    #[deps(low)]
    pub mod inner {
        pub fn a() { crate::low::f(); }
        pub fn b() { crate::mid::f(); } // SAID
    }
}

fn main() {}
"#;

#[test]
fn a_nested_list_narrows_and_never_widens() {
    let output = check("widened", WIDENED);
    assert_contains_messages(
        &output,
        &["module `inner` imports forbidden module `low` (not listed in `#[deps(...)]` of `app`)"],
    );
    let output = check("narrowed", NARROWED);
    assert_contains_messages(
        &output,
        &["module `inner` references forbidden module `mid` (not listed in `#[deps(...)]`)"],
    );
}

#[test]
fn each_list_that_forbids_a_path_reports_it_nearest_first() {
    let src = r#"
mod low { pub fn f() {} }

#[deps()]
mod app {
    #[deps()]
    pub mod inner {
        pub fn a() { crate::low::f(); }
    }
}

fn main() {}
"#;
    let dir = write_files("both", &[("main.rsfx", src)]);
    let (ok, output) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(!ok, "{output}");
    assert_eq!(lines_with_code(&output, "E0402"), [8, 8], "{output}");
    let own = output
        .find("module `inner` references forbidden module `low` (not listed in `#[deps(...)]`)");
    let enclosing = output.find(
        "module `inner` references forbidden module `low` (not listed in `#[deps(...)]` of `app`)",
    );
    assert!(
        own.is_some() && enclosing.is_some() && own < enclosing,
        "{output}"
    );

    // Listed in both, the module is allowed.
    check(
        "both-listed",
        "mod low { pub fn f() {} }\n\n#[deps(low)]\nmod app {\n    #[deps(low)]\n    pub mod inner {\n        pub fn a() { crate::low::f(); }\n    }\n}\n\nfn main() {}\n",
    );
}

const SIBLING: &str = r#"
#[deps()]
mod app {
    pub mod db { pub fn f() {} }

    #[deps(db)]
    pub mod web {
        pub fn a() { super::db::f(); }
    }
}

fn main() {}
"#;

const SIBLING_NOT_LISTED: &str = r#"
#[deps()]
mod app {
    pub mod db { pub fn f() {} }

    #[deps()]
    pub mod web {
        pub fn a() { super::db::f(); } // SAID
    }
}

fn main() {}
"#;

const SIBLING_SAME_NAME: &str = r#"
mod db { pub fn f() {} }

#[deps()]
mod app {
    pub mod db { pub fn f() {} }

    #[deps(db)]
    pub mod web {
        pub fn a() { crate::db::f(); } // SAID
        pub fn b() { super::db::f(); }
    }
}

fn main() {}
"#;

#[test]
fn each_list_decides_independently_what_is_allowed() {
    check("sibling", SIBLING);
    let output = check("sibling-not-listed", SIBLING_NOT_LISTED);
    assert_contains_messages(
        &output,
        &[
            "module `web` references forbidden module `app::db` (not listed in `#[deps(...)]`; list it as `db`)",
        ],
    );
    let output = check("sibling-of-a-name", SIBLING_SAME_NAME);
    assert_contains_messages(
        &output,
        &["module `web` references forbidden module `db` (not listed in `#[deps(...)]` of `app`)"],
    );
}

const DEEP: &str = r#"
mod low { pub fn f() {} }

mod out {
    #[deps()]
    pub mod app {
        pub mod plain {
            #[deps(low)]
            pub mod deep {
                pub fn a() { crate::low::f(); } // SAID
            }
        }
    }
}

fn main() {}
"#;

#[test]
fn an_outer_list_applies_and_is_named_from_the_root() {
    let output = check("deep", DEEP);
    assert_contains_messages(
        &output,
        &[
            "module `deep` references forbidden module `low` (not listed in `#[deps(...)]` of `out::app`)",
        ],
    );
}

const ENCLOSING_USE: &str = r#"
mod low { pub fn f() {} }

#[deps()]
mod app {
    use crate::low::f; // SAID

    #[deps()]
    pub mod inner {
        pub fn a() { super::f(); } // SAID
    }
}

fn main() {}
"#;

const USE_OF_TWO_LISTS: &str = r#"
mod low {
    pub fn f() {}
    pub fn g() {}
}

#[deps()]
mod app {
    use crate::low::f; // SAID

    #[deps(low)]
    pub mod inner {
        use crate::{app::f, low::g}; // SAID
    }
}

fn main() {}
"#;

#[test]
fn a_use_of_an_enclosing_module_is_resolved_for_each_list() {
    let output = check("use-around", ENCLOSING_USE);
    assert_contains_messages(
        &output,
        &[
            "module `app` imports forbidden module `low` (not listed in `#[deps(...)]`)",
            "module `inner` references forbidden module `low`, which `super::f` resolves to (not listed in `#[deps(...)]`)",
        ],
    );
    let output = check("use-of-two-lists", USE_OF_TWO_LISTS);
    assert_contains_messages(
        &output,
        &["module `inner` imports forbidden module `low` (not listed in `#[deps(...)]` of `app`)"],
    );
}

#[test]
fn a_nested_module_in_a_file_obeys_the_enclosing_list() {
    let inner = "pub fn a() { crate::low::f(); } // SAID\n";
    let app = "#[deps(low)]\npub mod inner;\n";
    let main = "mod low { pub fn f() {} }\n\n#[deps()]\nmod app;\n\nfn main() {}\n";
    let dir = write_files(
        "file-inside",
        &[
            ("main.rsfx", main),
            ("app.rsfx", app),
            ("app/inner.rsfx", inner),
        ],
    );
    let (ok, output) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(!ok, "{output}");
    assert_eq!(
        lines_with_code(&output, "E0402"),
        marked_lines(inner),
        "{output}"
    );
    assert_contains_messages(
        &output,
        &[
            "inner.rsfx:1:",
            "module `inner` references forbidden module `low` (not listed in `#[deps(...)]` of `app`)",
        ],
    );
}

#[test]
fn a_module_in_its_own_file_is_checked() {
    let app = "pub fn a() { crate::low::f(); } // SAID\n";
    let main = "mod low { pub fn f() {} }\n\n#[deps()]\nmod app;\n\nfn main() {}\n";
    let dir = write_files("file", &[("main.rsfx", main), ("app.rsfx", app)]);
    let (ok, output) = rsfx(&dir, &["check", "main.rsfx"]);
    assert!(!ok, "{output}");
    assert_eq!(
        lines_with_code(&output, "E0402"),
        marked_lines(app),
        "{output}"
    );
    assert_contains_messages(&output, &["app.rsfx:1:"]);
}

#[test]
fn a_path_under_cfg_is_checked() {
    let src = r#"
mod low { pub fn f() {} }
mod mid { pub fn f() {} }

#[deps(mid)]
mod app {
    #[cfg(unix)]
    use crate::low::f; // SAID
    #[cfg(not(unix))]
    use crate::mid::f;

    pub fn a() { f(); }
}

fn main() {}
"#;
    check("cfg", src);
}

#[test]
fn an_unparsable_item_header_is_reported() {
    // No other check parses the header of a `#[linear]` struct or of an `impl`.
    for (name, item) in [
        ("struct", "#[linear] struct S { x: }"),
        ("impl", "impl S T { fn f(&self) {} }"),
    ] {
        let src = format!("#[deps()]\nmod app {{\n    {item}\n}}\n\nfn main() {{}}\n");
        let dir = write_files(name, &[("main.rsfx", src.as_str())]);
        let (ok, output) = rsfx(&dir, &["check", "main.rsfx"]);
        assert!(!ok, "{output}");
        assert!(lines_with_code(&output, "E0001").contains(&3), "{output}");
        assert_contains_messages(
            &output,
            &["rsfx cannot parse this item, so it cannot check it"],
        );
    }
}

#[test]
fn an_unparsable_item_header_is_reported_once_under_two_lists() {
    for (name, item) in [
        ("struct-twice", "#[linear] struct S { x: }"),
        ("impl-twice", "impl S T { fn f(&self) {} }"),
    ] {
        let src = format!(
            "#[deps()]\nmod app {{\n    #[deps()]\n    pub mod inner {{\n        {item}\n    }}\n}}\n\nfn main() {{}}\n"
        );
        let dir = write_files(name, &[("main.rsfx", src.as_str())]);
        let (ok, output) = rsfx(&dir, &["check", "main.rsfx"]);
        assert!(!ok, "{output}");
        assert!(lines_with_code(&output, "E0001").contains(&5), "{output}");
        let count = output
            .matches("rsfx cannot parse this item, so it cannot check it")
            .count();
        assert_eq!(count, 1, "{output}");
    }
}

const FOREIGN: &str = r#"
mod low {
    pub struct T;
    pub struct U;
    pub struct V;
    pub struct W;
}

#[deps()]
mod app {
    unsafe extern "C" {
        pub safe fn take(t: crate::low::T); // SAID
        pub safe fn give() -> crate::low::U; // SAID
        pub safe static SEEN: crate::low::V; // SAID
        pub unsafe static KEPT: crate::low::W; // SAID
    }
}

fn main() {}
"#;

#[test]
fn types_of_safe_and_unsafe_foreign_items_are_checked() {
    check("foreign-types", FOREIGN);
}

#[test]
fn a_foreign_fn_argument_removed_by_cfg_is_not_reported() {
    for (name, item) in [
        ("foreign-cfg", "pub fn go(#[cfg(any())] t: crate::low::T);"),
        (
            "foreign-cfg-safe",
            "pub safe fn go(#[cfg(any())] t: crate::low::T);",
        ),
    ] {
        let src = format!(
            "mod low {{ pub struct T; }}\n\n#[deps()]\nmod app {{\n    unsafe extern \"C\" {{ {item} }}\n}}\n\nfn main() {{}}\n"
        );
        check(name, &src);
    }
}

#[test]
fn foreign_fn_argument_names_are_scoped_to_the_fn() {
    for (name, item) in [
        ("foreign-argument", "pub fn go(f: i32);"),
        ("foreign-argument-safe", "pub safe fn go(f: i32);"),
    ] {
        let src = format!(
            "mod low {{ pub fn f() {{}} }}\n\nuse low::f;\n\n#[deps()]\nmod app {{\n    use super::*;\n    unsafe extern \"C\" {{ {item} }}\n    pub fn a() {{ f(); }} // SAID\n}}\n\nfn main() {{}}\n"
        );
        check(name, &src);
    }
}

#[test]
fn a_macro_generated_name_belongs_to_the_invoking_module() {
    check(
        "made-name",
        r#"
mod low { pub fn f() {} }

use low::f;

#[deps()]
mod app {
    use super::*;
    macro_rules! make { ($n:ident) => { fn $n() {} }; }
    make!(f);
    pub fn a() { f(); }
}

fn main() {}
"#,
    );
}

#[test]
fn a_safe_foreign_fn_is_visible_as_its_visibility_says() {
    // `rustc` also reports a name that is not visible here, so only `E0402` is asserted.
    for (name, vis, expected_lines) in [
        ("foreign-seen-super", "pub(super)", vec![]),
        ("foreign-seen-pub", "pub", vec![13]),
    ] {
        let src = format!(
            "mod a {{\n    pub mod low {{\n        unsafe extern \"C\" {{\n            {vis} safe fn f();\n        }}\n    }}\n}}\n\nuse a::low::*;\n\n#[deps()]\nmod app {{\n    pub fn g() with {{ Ffi }} {{ crate::f(); }}\n}}\n\nfn main() {{}}\n"
        );
        let dir = write_files(name, &[("main.rsfx", src.as_str())]);
        let (_, output) = rsfx(&dir, &["check", "main.rsfx"]);
        assert_eq!(
            lines_with_code(&output, "E0402"),
            expected_lines,
            "{vis}: {output}"
        );
    }
}
