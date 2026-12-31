#[derive(Clone, Debug)]
pub(crate) struct __RsfxRng(u64);

impl __RsfxRng {
    pub(crate) fn new(seed: u64) -> Self {
        Self(seed)
    }

    pub(crate) fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
}

pub(crate) struct __RsfxSimClock(pub(crate) u64);
pub(crate) struct __RsfxSimDraw(pub(crate) __RsfxRng);

::std::thread_local! {
    /// The text format that each fallible constructor of a type last accepted, in this property.
    static __RSFX_TEXT_FORMATS: std::cell::RefCell<std::collections::BTreeMap<(&'static str, usize), u64>> = const { std::cell::RefCell::new(std::collections::BTreeMap::new()) };
    static __RSFX_SIMPLEST: std::cell::RefCell<std::collections::BTreeMap<&'static str, Vec<__RsfxTree>>> = const { std::cell::RefCell::new(std::collections::BTreeMap::new()) };
    /// The output lines of the property, each with whether it goes to stderr. Kept per property, so
    /// that they are printed in the order of the program.
    static __RSFX_LINES: std::cell::RefCell<Vec<(bool, String)>> = const { std::cell::RefCell::new(Vec::new()) };
    /// The sites that the current case reached.
    static __RSFX_HIT: std::cell::RefCell<std::collections::BTreeSet<&'static str>> = const { std::cell::RefCell::new(std::collections::BTreeSet::new()) };
    /// The `covers` that the current case met, by name; `false`: the expression panicked.
    static __RSFX_COVERED: std::cell::RefCell<std::collections::BTreeMap<&'static str, bool>> = const { std::cell::RefCell::new(std::collections::BTreeMap::new()) };
    static __RSFX_OUTCOME: std::cell::Cell<Option<&'static str>> = const { std::cell::Cell::new(None) };
    static __RSFX_PANIC_MESSAGE: std::cell::RefCell<String> = const { std::cell::RefCell::new(String::new()) };
}

/// The panic hook: records the panic message, to report it only with a counterexample.
fn __rsfx_record_panic(info: &std::panic::PanicHookInfo<'_>) {
    let message = info.payload();
    let message = message.downcast_ref::<&str>().map(|s| s.to_string())
        .or_else(|| message.downcast_ref::<String>().cloned())
        .unwrap_or_else(|| "it panicked".to_string());
    __RSFX_PANIC_MESSAGE.with(|last| *last.borrow_mut() = message);
}

fn __rsfx_report(is_error: bool, line: String) {
    __RSFX_LINES.with(|lines| lines.borrow_mut().push((is_error, line)));
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum __RsfxKind {
    Verified,
    Smoke,
}

/// What the runner of a property returns: whether it passed, or why it is skipped.
pub(crate) type __RsfxRan = Result<bool, String>;
/// The properties to run, each with its name, its kind, and its runner.
pub(crate) type __RsfxTests = Vec<(&'static str, __RsfxKind, fn() -> __RsfxRan)>;
pub(crate) type __RsfxMocks = Vec<__RsfxMock>;

/// Runs the tests and reports them. Returns whether they passed: not if one failed, or if there are
/// properties but none could be tested. `all`: the names of every property; `skipped`: those that
/// cannot be run, each with the reason.
pub(crate) fn __rsfx_main(
    all: &[&'static str],
    skipped: &[(&'static str, &'static str)],
    mocks: fn(&mut __RsfxMocks),
    tests: fn(&mut __RsfxTests),
) -> bool {
    std::panic::set_hook(Box::new(__rsfx_record_panic));
    let mut skipped: Vec<(&str, String)> = skipped.iter().map(|(name, why)| (*name, why.to_string())).collect();
    let mut used_mocks = Vec::new();
    mocks(&mut used_mocks);
    __RSFX_MOCKS.get_or_init(|| used_mocks);
    let mut run = Vec::new();
    tests(&mut run);
    let left_out = all.iter().filter(|name| run.iter().all(|(ran, _, _)| ran != *name));
    skipped.extend(left_out.map(|name| (*name, "it is excluded by `#[cfg]`".to_string())));
    let mut failed = 0usize;
    let mut tried = 0usize;
    let mut smoked = 0usize;
    for ((name, kind, _), (result, lines)) in run.iter().zip(__rsfx_run_all(&run)) {
        for (is_error, line) in lines {
            if is_error { ::std::eprintln!("{line}") } else { ::std::println!("{line}") }
        }
        match result {
            Ok(true) => match kind {
                __RsfxKind::Verified => tried += 1,
                __RsfxKind::Smoke => smoked += 1,
            },
            Ok(false) => { failed += 1; ::std::eprintln!("__RSFX_FAILED {name}"); }
            Err(why) => skipped.push((*name, why)),
        }
    }
    for (name, why) in &skipped {
        ::std::eprintln!("SKIPPED {name}: {why}");
    }
    if failed > 0 { return false; }
    match (tried, smoked, skipped.len()) {
        (0, 0, 0) => ::std::println!("NO PROPERTY TESTS"),
        // Nothing was tested, though there were properties to test.
        (0, 0, _) => return false,
        (ran, 0, 0) => ::std::println!("ALL {ran} PROPERTY TEST(S) PASSED"),
        (ran, 0, not) => ::std::println!("{ran} PROPERTY TEST(S) PASSED, {not} SKIPPED"),
        (ran, smk, 0) => ::std::println!("{ran} PROPERTY TEST(S) PASSED, {smk} SMOKE CHECK(S) PASSED"),
        (ran, smk, not) => ::std::println!("{ran} PROPERTY TEST(S) PASSED, {smk} SMOKE CHECK(S) PASSED, {not} SKIPPED"),
    }
    true
}

type __RsfxDone = (__RsfxRan, Vec<(bool, String)>);

/// Runs all the properties in parallel on every available core; a thread runs one property at a
/// time.
fn __rsfx_run_all(run: &[(&'static str, __RsfxKind, fn() -> __RsfxRan)]) -> Vec<__RsfxDone> {
    let next = std::sync::atomic::AtomicUsize::new(0);
    let done: std::sync::Mutex<Vec<Option<__RsfxDone>>> = std::sync::Mutex::new(run.iter().map(|_| None).collect());
    let work = || loop {
        let at = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let Some((name, _, property)) = run.get(at) else { return };
        // The tested functions catch their own panics, so a panic here is a bug of the runner.
        let result = __rsfx_caught(property).unwrap_or_else(|| {
            __rsfx_report(true, ::std::format!("FAILED {name}: internal error in `rsfx test`: {}", __rsfx_panic_message()));
            Ok(false)
        });
        let lines = __RSFX_LINES.with(|lines| lines.take());
        done.lock().unwrap_or_else(|e| e.into_inner())[at] = Some((result, lines));
    };
    let threads = std::thread::available_parallelism().map_or(1, |cores| cores.get()).min(run.len());
    std::thread::scope(|scope| {
        for _ in 0..threads {
            // The same stack size as the main thread.
            if std::thread::Builder::new().stack_size(8 << 20).spawn_scoped(scope, work).is_err() {
                work();
            }
        }
    });
    done.into_inner().unwrap_or_else(|e| e.into_inner()).into_iter().flatten().collect()
}

fn __rsfx_panic_message() -> String {
    __RSFX_PANIC_MESSAGE.with(|last| last.borrow().clone())
}

/// The state from which the inputs of one case are generated.
pub(crate) struct __RsfxInputs<'n> {
    rng: __RsfxRng,
    /// The numeric literals of the property.
    ints: &'n [i128],
    /// The integer literals above `u64::MAX`.
    wide_ints: &'n [u128],
    floats: &'n [f64],
    /// The values generated so far in this case: a later one may repeat one or be next to it.
    previous_ints: Vec<i128>,
    /// Those of them above `i128::MAX`.
    previous_wide_ints: Vec<u128>,
    previous_floats: Vec<f64>,
    previous_texts: Vec<String>,
    /// The same for the values of the program's own types, by the type.
    previous_values: Vec<(&'static str, __RsfxTree)>,
    /// The nesting depth of the value being generated.
    depth: usize,
    /// Up to this depth, a list is as long as an argument of the property: 1 for the arguments of a
    /// `#[generator]` that is called at depth 0.
    unnested_depth: usize,
    /// Whether texts should have formats that programs often require: digests, dates, paths.
    formatted: bool,
    /// The text format to reuse, if one was used before, and the one used last.
    format: Option<u64>,
    last_format: Option<u64>,
    /// How many more constructor attempts this case may make.
    budget: usize,
    /// The calls that all failed: "constructor call of `Name`".
    failed_call: &'static str,
}

impl<'n> __RsfxInputs<'n> {
    fn new(seed: u64, ints: &'n [i128], wide_ints: &'n [u128], floats: &'n [f64]) -> Self {
        Self { rng: __RsfxRng::new(seed), ints, wide_ints, floats, previous_ints: Vec::new(), previous_wide_ints: Vec::new(), previous_floats: Vec::new(), previous_texts: Vec::new(), previous_values: Vec::new(), depth: 0, unnested_depth: 0, formatted: false, format: None, last_format: None, budget: 2000, failed_call: "" }
    }

    fn below(&mut self, n: u64) -> u64 {
        self.rng.next_u64() % n
    }

    /// Returns a number between `a` and `b`, both included.
    fn between(&mut self, a: i128, b: i128) -> i128 {
        let (low, high) = (a.min(b), a.max(b));
        low + (self.rng.next_u64() as u128 % (high - low + 1) as u128) as i128
    }

    /// Returns a number with a random bit length of up to 64.
    fn any_length(&mut self) -> i128 {
        let bits = self.below(65);
        if bits == 0 { 0 } else { (self.rng.next_u64() >> (64 - bits)) as i128 }
    }

    fn int(&mut self, attempt: usize, least: i128, most: i128) -> i128 {
        let fits = |n: &i128| (least..=most).contains(n);
        let first = [0, 1, most, least];
        let value = match first.get(attempt) {
            Some(edge) => *edge,
            None => {
                let mut value = 0;
                // Generate again if the value does not fit the type.
                for _ in 0..8 {
                    value = self.any_int(least, most);
                    if fits(&value) { break; }
                }
                value.clamp(least, most)
            }
        };
        self.previous_ints.push(value);
        value
    }

    fn any_int(&mut self, least: i128, most: i128) -> i128 {
        let sign = if least < 0 && self.below(2) == 0 { -1 } else { 1 };
        match self.below(20) {
            0..=3 => sign * self.below(11) as i128,
            4..=9 => sign * self.below(1000) as i128,
            10..=12 => sign * self.any_length(),
            13 => [most, most - 1, most / 2, most / 2 + 1, least, least + 1][self.below(6) as usize],
            14..=15 if !self.previous_ints.is_empty() => {
                let at = self.below(self.previous_ints.len() as u64) as usize;
                self.previous_ints[at].saturating_add(self.between(-1, 1))
            }
            _ if self.ints.is_empty() => sign * self.any_length(),
            16..=17 => {
                let (a, b) = (self.below(self.ints.len() as u64), self.below(self.ints.len() as u64));
                sign * self.between(self.ints[a as usize], self.ints[b as usize])
            }
            _ => {
                let at = self.below(self.ints.len() as u64) as usize;
                sign * self.ints[at].saturating_add(self.between(-1, 1))
            }
        }
    }

    /// Returns a 128-bit integer as whether it is negative and its magnitude. `least` is the
    /// magnitude of the `MIN` of the type, `most` its `MAX`.
    fn wide_int(&mut self, attempt: usize, least: u128, most: u128) -> (bool, u128) {
        let first = [(false, 0), (false, 1), (false, most), (least > 0, least)];
        let (negative, size) = match first.get(attempt) {
            Some(edge) => *edge,
            None => {
                let (negative, size) = self.any_wide_int(least, most);
                (negative, size.min(if negative { least } else { most }))
            }
        };
        // `MIN` of `i128` is the only negative value whose magnitude is not an `i128`.
        match i128::try_from(size) {
            _ if negative => self.previous_ints.push((size as i128).wrapping_neg()),
            Ok(value) => self.previous_ints.push(value),
            Err(_) => self.previous_wide_ints.push(size),
        }
        (negative, size)
    }

    fn any_wide_int(&mut self, least: u128, most: u128) -> (bool, u128) {
        let negative = least > 0 && self.below(2) == 0;
        let previous = self.previous_ints.len() + self.previous_wide_ints.len();
        let literals = self.ints.len() + self.wide_ints.len();
        let size = match self.below(20) {
            0..=3 => u128::from(self.below(11)),
            4..=9 => u128::from(self.below(1000)),
            10..=12 => self.any_wide_length(),
            13 => {
                let lowest = if least > 0 { [(true, least), (true, least - 1)] } else { [(false, 0), (false, 1)] };
                let edges = [(false, most), (false, most - 1), (false, most / 2), (false, most / 2 + 1), lowest[0], lowest[1]];
                return edges[self.below(6) as usize];
            }
            14..=15 if previous > 0 => {
                let at = self.below(previous as u64) as usize;
                let (negative, size) = match self.previous_ints.get(at) {
                    Some(value) => (*value < 0, value.unsigned_abs()),
                    None => (false, self.previous_wide_ints[at - self.previous_ints.len()]),
                };
                return (negative, self.next_to(size));
            }
            _ if literals == 0 => self.any_wide_length(),
            16..=17 => {
                let (a, b) = (self.below(literals as u64), self.below(literals as u64));
                let (a, b) = (self.literal(a as usize), self.literal(b as usize));
                let (low, high) = (a.min(b), a.max(b));
                let any = self.next_u128();
                // The width does not fit a `u128` if the two are its whole range.
                (high - low).checked_add(1).map_or(any, |width| low + any % width)
            }
            _ => {
                let at = self.below(literals as u64) as usize;
                let literal = self.literal(at);
                self.next_to(literal)
            }
        };
        (negative, size)
    }

    /// Returns the integer literal at `at`, counting those above `u64::MAX` last.
    fn literal(&self, at: usize) -> u128 {
        match self.ints.get(at) {
            Some(int) => int.unsigned_abs(),
            None => self.wide_ints[at - self.ints.len()],
        }
    }

    /// Returns `size` or a number next to it.
    fn next_to(&mut self, size: u128) -> u128 {
        match self.between(-1, 1) {
            -1 => size.saturating_sub(1),
            1 => size.saturating_add(1),
            _ => size,
        }
    }

    fn next_u128(&mut self) -> u128 {
        let high = u128::from(self.rng.next_u64());
        high << 64 | u128::from(self.rng.next_u64())
    }

    /// Returns a number with a random bit length of up to 128.
    fn any_wide_length(&mut self) -> u128 {
        let bits = self.below(129);
        if bits == 0 { 0 } else { self.next_u128() >> (128 - bits) }
    }

    /// Returns a float of up to about a thousand, or near the literals of the property: large floats
    /// are imprecise, so a tolerance such as `< 1e-9` would fail on rounding errors alone.
    fn float(&mut self, attempt: usize) -> f64 {
        let value = match [0.0, 1.0, -1.0].get(attempt) {
            Some(edge) => *edge,
            None => self.any_float(),
        };
        self.previous_floats.push(value);
        value
    }

    fn any_float(&mut self) -> f64 {
        let sign = if self.below(4) == 0 { -1.0 } else { 1.0 };
        match self.below(20) {
            0..=2 => sign * self.below(11) as f64,
            3..=5 => sign * self.below(1_000_000) as f64 / 1_000_000.0,
            13..=14 if !self.previous_floats.is_empty() => {
                let at = self.below(self.previous_floats.len() as u64) as usize;
                self.previous_floats[at] + self.between(-1, 1) as f64
            }
            15..=16 if !self.floats.is_empty() => {
                let (a, b) = (self.below(self.floats.len() as u64), self.below(self.floats.len() as u64));
                let part = self.below(1001) as f64 / 1000.0;
                sign * (self.floats[a as usize] * (1.0 - part) + self.floats[b as usize] * part)
            }
            17..=19 if !self.floats.is_empty() => {
                let at = self.below(self.floats.len() as u64) as usize;
                let near = [0.0, 0.0, 1.0, -1.0, 0.01, -0.01][self.below(6) as usize];
                sign * self.floats[at] + near
            }
            _ => sign * self.below(100_000) as f64 / 100.0,
        }
    }
}

/// How a value is constructed. The runner keeps, shrinks, and shows this tree, because the value
/// itself may implement neither `Clone` nor `Debug`.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum __RsfxTree {
    Int(i128),
    /// A `u128`, which an `i128` cannot hold.
    Uint(u128),
    Float(f64),
    Text(String),
    /// The elements of a tuple, a list or an `Option`.
    Seq(Vec<__RsfxTree>),
    /// The index of a constructor of a type, and its arguments.
    Ctor(usize, Vec<__RsfxTree>),
}

impl __RsfxTree {
    fn seq(&self) -> &[__RsfxTree] {
        match self { __RsfxTree::Seq(seq) => seq, _ => &[] }
    }
    fn size(&self) -> usize {
        match self {
            __RsfxTree::Seq(parts) | __RsfxTree::Ctor(_, parts) => 1 + parts.iter().map(__RsfxTree::size).sum::<usize>(),
            __RsfxTree::Text(text) => 1 + text.len() / 16,
            _ => 1,
        }
    }
    fn texts<'t>(&'t self, all: &mut Vec<&'t String>) {
        match self {
            __RsfxTree::Text(text) => all.push(text),
            __RsfxTree::Seq(parts) | __RsfxTree::Ctor(_, parts) => parts.iter().for_each(|part| part.texts(all)),
            _ => {}
        }
    }
    fn with_text(&self, was: &str, is: &str) -> Self {
        let all = |parts: &[Self]| parts.iter().map(|part| part.with_text(was, is)).collect();
        match self {
            __RsfxTree::Text(text) if text == was => __RsfxTree::Text(is.to_string()),
            __RsfxTree::Seq(parts) => __RsfxTree::Seq(all(parts)),
            __RsfxTree::Ctor(ctor, parts) => __RsfxTree::Ctor(*ctor, all(parts)),
            other => other.clone(),
        }
    }
    pub(crate) fn ctor(&self) -> (usize, &[__RsfxTree]) {
        match self { __RsfxTree::Ctor(ctor, parts) => (*ctor, parts), _ => (usize::MAX, &[]) }
    }
}

type __RsfxShrink = fn(&__RsfxTree) -> Vec<__RsfxTree>;

/// Shrinks each part in turn.
fn __rsfx_shrink_parts(parts: &[__RsfxTree], shrink: impl Fn(usize, &__RsfxTree) -> Vec<__RsfxTree>) -> Vec<Vec<__RsfxTree>> {
    let mut all = Vec::new();
    for (at, part) in parts.iter().enumerate() {
        for smaller in shrink(at, part) {
            let mut with = parts.to_vec();
            with[at] = smaller;
            all.push(with);
        }
    }
    all
}

/// Shrinks a constructed value. The constructors from `first_method` on are methods: their first
/// argument is a value of the same type.
pub(crate) fn __rsfx_shrink_constructed<T: __RsfxGen>(tree: &__RsfxTree, first_method: usize, constructors: &[&[__RsfxShrink]]) -> Vec<__RsfxTree> {
    let (ctor, parts) = tree.ctor();
    let Some(shrinks) = constructors.get(ctor) else { return Vec::new() };
    // An earlier constructor without arguments is the simplest.
    let nullary = constructors[..ctor].iter().enumerate().filter(|(_, args)| args.is_empty());
    let mut all: Vec<__RsfxTree> = nullary.map(|(at, _)| __RsfxTree::Ctor(at, Vec::new())).collect();
    // The simplest values of the type that are smaller than this one.
    let size = tree.size();
    all.extend(__rsfx_simplest::<T>(first_method).into_iter().filter(|simple| simple.size() < size));
    all.extend(parts.first().filter(|_| ctor >= first_method).cloned());
    let smaller = __rsfx_shrink_parts(parts, |at, part| shrinks[at](part));
    all.extend(smaller.into_iter().map(|parts| __RsfxTree::Ctor(ctor, parts)));
    all
}

/// Returns the first value of each constructor that is not a method (at most 8 constructors), the
/// smallest first.
fn __rsfx_simplest<T: __RsfxGen>(first_method: usize) -> Vec<__RsfxTree> {
    let of = std::any::type_name::<T>();
    if let Some(known) = __RSFX_SIMPLEST.with(|all| all.borrow().get(of).cloned()) {
        return known;
    }
    // An empty entry for recursive calls while the values are generated.
    __RSFX_SIMPLEST.with(|all| all.borrow_mut().insert(of, Vec::new()));
    let values = (0..first_method.min(8)).filter_map(|attempt| T::sample(&mut __RsfxInputs::new(1, &[], &[], &[]), attempt));
    let mut values: Vec<__RsfxTree> = values.collect();
    values.sort_by_key(__RsfxTree::size);
    __RSFX_SIMPLEST.with(|all| all.borrow_mut().insert(of, values.clone()));
    values
}

/// The syntax in which a constructor call is shown.
pub(crate) enum __RsfxForm {
    Unit,
    Call,
    Fields(&'static [&'static str]),
}

pub(crate) fn __rsfx_show_constructed(tree: &__RsfxTree, constructors: &[(&str, __RsfxForm, &[fn(&__RsfxTree) -> String])]) -> String {
    let (ctor, parts) = tree.ctor();
    let Some((path, form, shows)) = constructors.get(ctor) else { return String::new() };
    let shown: Vec<String> = parts.iter().zip(*shows).map(|(part, show)| show(part)).collect();
    match form {
        __RsfxForm::Unit => path.to_string(),
        __RsfxForm::Call => ::std::format!("{path}({})", shown.join(", ")),
        __RsfxForm::Fields(names) => {
            let set: Vec<String> = names.iter().zip(shown).map(|(name, value)| ::std::format!("{name}: {value}")).collect();
            ::std::format!("{path} {{ {} }}", set.join(", "))
        }
    }
}

/// Returns the result of `run`, or `None` if it panics.
pub(crate) fn __rsfx_caught<T>(run: impl FnOnce() -> T) -> Option<T> {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(run)).ok()
}

impl __RsfxInputs<'_> {
    /// Generates a value of the program's own type: tries constructors until a call succeeds.
    pub(crate) fn construct<T: __RsfxGen>(
        &mut self,
        // As in `failed_call`.
        call: &'static str,
        // Whether the only constructor is a `#[generator]`.
        has_generator: bool,
        attempt: usize,
        ranks: &[usize],
        // The number of constructors that are not methods; they come first.
        first_method: usize,
        fallible: &[bool],
        parts: &dyn Fn(usize, &mut Self, usize) -> Option<Vec<__RsfxTree>>,
    ) -> Option<__RsfxTree> {
        let of = std::any::type_name::<T>();
        if attempt > 1 && self.below(5) == 0 {
            let same: Vec<usize> = (0..self.previous_values.len()).filter(|at| self.previous_values[*at].0 == of).collect();
            if !same.is_empty() {
                let at = same[self.below(same.len() as u64) as usize];
                return Some(self.previous_values[at].1.clone());
            }
        }
        let (was_formatted, was_format) = (self.formatted, self.format);
        let was_unnested_depth = self.unnested_depth;
        if has_generator && self.depth == 0 { self.unnested_depth = 1; }
        self.depth += 1;
        let mut found = None;
        for again in 0..32 {
            if self.budget == 0 { break; }
            self.budget -= 1;
            let nearest = (0..ranks.len()).min_by_key(|ctor| ranks[*ctor]).unwrap_or(0);
            let ctor = match attempt {
                _ if self.depth > 5 && again < 16 => nearest,
                _ if again == 0 && attempt < first_method => attempt,
                _ if first_method > 0 && self.below(2) == 0 => self.below(first_method as u64) as usize,
                _ => self.below(ranks.len() as u64) as usize,
            };
            // The first attempts generate zeros and empty values; those calls failed.
            let attempt = if again == 0 { attempt } else { attempt.max(9) };
            self.formatted = was_formatted || (fallible[ctor] && again >= 4 && again % 4 != 0);
            let used = __RSFX_TEXT_FORMATS.with(|formats| formats.borrow().get(&(of, ctor)).copied());
            self.format = used.filter(|_| again < 4 && attempt > 1);
            self.formatted |= self.format.is_some();
            self.last_format = None;
            let Some(parts) = parts(ctor, self, attempt) else {
                if ranks.len() == 1 { break; }
                continue;
            };
            let tree = __RsfxTree::Ctor(ctor, parts);
            if !fallible[ctor] || __rsfx_caught(|| T::build(&tree).is_some()) == Some(true) {
                if let Some(format) = self.last_format.filter(|_| fallible[ctor] && self.format.is_none()) {
                    __RSFX_TEXT_FORMATS.with(|formats| formats.borrow_mut().insert((of, ctor), format));
                }
                found = Some(tree);
                break;
            }
            self.failed_call = call;
        }
        self.depth -= 1;
        self.unnested_depth = was_unnested_depth;
        (self.formatted, self.format, self.last_format) = (was_formatted, was_format, None);
        let found = found?;
        self.previous_values.push((of, found.clone()));
        Some(found)
    }

    /// Returns the length of a list: shorter in deeply nested values.
    fn len(&mut self, attempt: usize) -> usize {
        let depth = if self.depth <= self.unnested_depth { 0 } else { self.depth };
        match attempt {
            0 => 0,
            1 => 1,
            _ if depth > 4 => 0,
            // Some constructors require a length.
            _ if self.formatted && depth < 4 && self.below(4) == 0 => 8 + self.below(33) as usize,
            // Many values are already generated.
            _ if self.previous_values.len() > 40 => self.below(2) as usize,
            // Sometimes long, for a list that is not nested: a property may need many steps to reach
            // a state.
            _ if depth == 0 && self.below(4) == 0 => self.below(33) as usize,
            _ => self.below((9 >> depth).max(2)) as usize,
        }
    }

    fn text(&mut self, attempt: usize) -> String {
        const ALPHABET: &[u8] = b"abcdefghijklmnopqrstuvwxyz0123456789_-";
        if attempt > 1 && !self.previous_texts.is_empty() && self.below(8) == 0 {
            let at = self.below(self.previous_texts.len() as u64) as usize;
            return self.previous_texts[at].clone();
        }
        let value = if self.formatted {
            self.formatted_text()
        } else {
            let len = match attempt {
                0 => 0,
                1 => 1,
                _ => self.below(13) as usize,
            };
            match self.below(12) {
                // Several lines of words, with characters other than plain letters.
                0 if attempt > 1 => (0..len).map(|_| ["\n", " ", "a", "b", "+", "-", "A", "é"][self.below(8) as usize]).collect(),
                _ => self.letters(ALPHABET, len),
            }
        };
        self.previous_texts.push(value.clone());
        value
    }

    fn letters(&mut self, of: &[u8], len: usize) -> String {
        (0..len).map(|_| of[self.below(of.len() as u64) as usize] as char).collect()
    }

    /// Returns a text in a format that programs often require.
    fn formatted_text(&mut self) -> String {
        const HEX: &[u8] = b"0123456789abcdef";
        const SMALL: &[u8] = b"abcdefghijklmnopqrstuvwxyz";
        let word = |inputs: &mut Self| {
            let len = 1 + inputs.below(8) as usize;
            inputs.letters(SMALL, len)
        };
        // Sometimes use another format: a constructor may take several texts in different formats.
        let other = self.below(12);
        let format = self.format.filter(|_| other != 0).unwrap_or(other);
        self.last_format = Some(format);
        match format {
            0 | 1 => word(self),
            2 => self.letters(HEX, 64),
            3 => self.letters(HEX, 40),
            4 => self.letters(HEX, 32),
            5 | 6 => {
                let version = if self.below(2) == 0 { '4' } else { '7' };
                let (a, b, c) = (self.letters(HEX, 8), self.letters(HEX, 4), self.letters(HEX, 3));
                let (d, e, f) = (self.letters(b"89ab", 1), self.letters(HEX, 3), self.letters(HEX, 12));
                ::std::format!("{a}-{b}-{version}{c}-{d}{e}-{f}")
            }
            7 => self.any_length().to_string(),
            8 => ::std::format!("{}/{}.{}", word(self), word(self), word(self)),
            9 => {
                let (month, day) = (1 + self.below(12), 1 + self.below(28));
                let date = ::std::format!("{:04}-{month:02}-{day:02}", 1970 + self.below(130));
                let (hour, minute, second) = (self.below(24), self.below(60), self.below(60));
                if self.below(2) == 0 { date } else { ::std::format!("{date}T{hour:02}:{minute:02}:{second:02}Z") }
            }
            10 => ::std::format!("{}@{}.{}", word(self), word(self), word(self)),
            _ => ::std::format!("{}.{}.{}", self.below(10), self.below(20), self.below(30)),
        }
    }
}

#[diagnostic::on_unimplemented(message = "`rsfx test` cannot generate a value of type `{Self}`")]
pub(crate) trait __RsfxGen: Sized {
    /// `None`: every constructor call failed.
    fn sample(inputs: &mut __RsfxInputs<'_>, attempt: usize) -> Option<__RsfxTree>;
    fn shrink(tree: &__RsfxTree) -> Vec<__RsfxTree>;
    /// `None` if a constructor call fails.
    fn build(tree: &__RsfxTree) -> Option<Self>;
    fn show(tree: &__RsfxTree) -> String;
}

/// Names the type `T` of a `#[generator]` by its return type, `Option<T>` or `Result<T, E>`: the
/// module of the generator may have no other name for it. In the type of a function, the return
/// type may omit its lifetimes.
pub(crate) trait __RsfxMade { type Value; }
impl<T> __RsfxMade for fn(&'static ()) -> Option<T> { type Value = T; }
impl<T, E> __RsfxMade for fn(&'static ()) -> Result<T, E> { type Value = T; }

/// A value of an integer type of up to 64 bits.
macro_rules! __rsfx_narrow_int {
    ($inputs:ident, $attempt:ident, $ty:ty) => {
        $inputs.int($attempt, <$ty>::MIN as i128, <$ty>::MAX as i128)
    };
}

macro_rules! __rsfx_i128 {
    ($inputs:ident, $attempt:ident, $ty:ty) => {{
        let (negative, size) = $inputs.wide_int($attempt, <$ty>::MIN.unsigned_abs(), <$ty>::MAX as u128);
        let value = size as $ty;
        if negative { value.wrapping_neg() } else { value }
    }};
}

macro_rules! __rsfx_u128 {
    ($inputs:ident, $attempt:ident, $ty:ty) => {
        $inputs.wide_int($attempt, 0, <$ty>::MAX).1
    };
}

/// Implements `__RsfxGen` for integer types: `$sample` generates a value, and the tree holds it in
/// `$variant`.
macro_rules! __rsfx_ints {
    ($variant:ident, $sample:ident, $($ty:ty)*) => { $(
        impl __RsfxGen for $ty {
            fn sample(inputs: &mut __RsfxInputs<'_>, attempt: usize) -> Option<__RsfxTree> {
                Some(__RsfxTree::$variant($sample!(inputs, attempt, $ty)))
            }
            /// The smallest candidate comes first: shrinking then halves the distance to the
            /// smallest failing value.
            #[allow(unused_comparisons)]
            fn shrink(tree: &__RsfxTree) -> Vec<__RsfxTree> {
                let Some(n) = Self::build(tree) else { return Vec::new() };
                let mut all = Vec::new();
                if n < 0 {
                    all.extend(n.checked_neg());
                }
                let mut less = n;
                while less != 0 {
                    all.push(n - less);
                    less /= 2;
                }
                all.into_iter().map(|n| __RsfxTree::$variant(n as _)).collect()
            }
            fn build(tree: &__RsfxTree) -> Option<Self> {
                match tree { __RsfxTree::$variant(n) => <$ty>::try_from(*n).ok(), _ => None }
            }
            fn show(tree: &__RsfxTree) -> String { __rsfx_debug::<Self>(tree) }
        }
    )* };
}
__rsfx_ints!(Int, __rsfx_narrow_int, u8 u16 u32 u64 usize i8 i16 i32 i64 isize);
__rsfx_ints!(Int, __rsfx_i128, i128);
__rsfx_ints!(Uint, __rsfx_u128, u128);

fn __rsfx_debug<T: __RsfxGen + std::fmt::Debug>(tree: &__RsfxTree) -> String {
    T::build(tree).map(|value| ::std::format!("{value:?}")).unwrap_or_default()
}

macro_rules! __rsfx_floats {
    ($($ty:ty)*) => { $(
        impl __RsfxGen for $ty {
            fn sample(inputs: &mut __RsfxInputs<'_>, attempt: usize) -> Option<__RsfxTree> {
                Some(__RsfxTree::Float(inputs.float(attempt)))
            }
            fn shrink(tree: &__RsfxTree) -> Vec<__RsfxTree> {
                let &__RsfxTree::Float(n) = tree else { return Vec::new() };
                let mut all = ::std::vec![0.0, -n];
                all.extend([1.0, 10.0, 100.0].map(|part| (n * part).trunc() / part));
                let mut less = n.trunc();
                while less.abs() >= 1.0 {
                    all.push(n - less);
                    less = (less / 2.0).trunc();
                }
                // Keep only values nearer to zero, or the positive value of a negative one, so that shrinking
                // terminates.
                all.retain(|to| to.abs() < n.abs() || (n < 0.0 && *to == -n));
                all.into_iter().map(__RsfxTree::Float).collect()
            }
            fn build(tree: &__RsfxTree) -> Option<Self> {
                match tree { __RsfxTree::Float(n) => Some(*n as $ty), _ => None }
            }
            fn show(tree: &__RsfxTree) -> String { __rsfx_debug::<Self>(tree) }
        }
    )* };
}
__rsfx_floats!(f32 f64);

impl __RsfxGen for bool {
    fn sample(inputs: &mut __RsfxInputs<'_>, attempt: usize) -> Option<__RsfxTree> {
        Some(__RsfxTree::Int(match attempt {
            0 => 0,
            1 => 1,
            _ => inputs.below(2) as i128,
        }))
    }
    fn shrink(tree: &__RsfxTree) -> Vec<__RsfxTree> {
        if *tree == __RsfxTree::Int(1) { ::std::vec![__RsfxTree::Int(0)] } else { Vec::new() }
    }
    fn build(tree: &__RsfxTree) -> Option<Self> { Some(*tree == __RsfxTree::Int(1)) }
    fn show(tree: &__RsfxTree) -> String { __rsfx_debug::<Self>(tree) }
}

impl __RsfxGen for char {
    fn sample(inputs: &mut __RsfxInputs<'_>, attempt: usize) -> Option<__RsfxTree> {
        const OTHERS: &[char] = &['a', ' ', '0', 'Z', '/', '.', '"', '\n', '\0', 'é', 'あ', '🙂', char::MAX];
        let any = |inputs: &mut __RsfxInputs<'_>| OTHERS[inputs.below(OTHERS.len() as u64) as usize];
        let value = match attempt {
            0 => 'a',
            _ if inputs.below(3) == 0 => any(inputs),
            _ => (b' ' + inputs.below(95) as u8) as char,
        };
        Some(__RsfxTree::Int(value as i128))
    }
    fn shrink(tree: &__RsfxTree) -> Vec<__RsfxTree> {
        let a = __RsfxTree::Int('a' as i128);
        if *tree == a { Vec::new() } else { ::std::vec![a] }
    }
    fn build(tree: &__RsfxTree) -> Option<Self> {
        match tree { __RsfxTree::Int(n) => char::from_u32(*n as u32), _ => None }
    }
    fn show(tree: &__RsfxTree) -> String { __rsfx_debug::<Self>(tree) }
}

impl __RsfxGen for String {
    fn sample(inputs: &mut __RsfxInputs<'_>, attempt: usize) -> Option<__RsfxTree> {
        Some(__RsfxTree::Text(inputs.text(attempt)))
    }
    fn shrink(tree: &__RsfxTree) -> Vec<__RsfxTree> {
        let __RsfxTree::Text(text) = tree else { return Vec::new() };
        if text.is_empty() {
            return Vec::new();
        }
        let mut out = ::std::vec![String::new()];
        let chars: Vec<char> = text.chars().collect();
        // Some constructors accept only one length.
        out.extend(Some("a".repeat(chars.len())).filter(|plain| plain != text));
        if chars.len() > 1 {
            let mid = chars.len() / 2;
            out.push(chars[..mid].iter().collect());
            out.push(chars[mid..].iter().collect());
            for i in 0..chars.len() {
                let mut without = chars.clone();
                without.remove(i);
                out.push(without.into_iter().collect());
            }
        }
        for i in 0..chars.len() {
            if chars[i] != 'a' {
                let mut simpler = chars.clone();
                simpler[i] = 'a';
                out.push(simpler.into_iter().collect());
            }
        }
        out.into_iter().map(__RsfxTree::Text).collect()
    }
    fn build(tree: &__RsfxTree) -> Option<Self> {
        match tree { __RsfxTree::Text(text) => Some(text.clone()), _ => None }
    }
    fn show(tree: &__RsfxTree) -> String { __rsfx_debug::<Self>(tree) }
}

/// Implements `__RsfxGen` for a type by delegating to another type and converting.
macro_rules! __rsfx_delegate {
    ($([$($of:tt)*] $ty:ty, $like:ty, $to:expr;)*) => { $(
        impl<$($of)*> __RsfxGen for $ty {
            fn sample(inputs: &mut __RsfxInputs<'_>, attempt: usize) -> Option<__RsfxTree> { <$like>::sample(inputs, attempt) }
            fn shrink(tree: &__RsfxTree) -> Vec<__RsfxTree> { <$like>::shrink(tree) }
            fn build(tree: &__RsfxTree) -> Option<Self> { <$like>::build(tree).map($to) }
            fn show(tree: &__RsfxTree) -> String { <$like>::show(tree) }
        }
    )* };
}
__rsfx_delegate! {
    [T: __RsfxGen + 'static] &'static T, T, |value| &*Box::leak(Box::new(value));
    [T: __RsfxGen + 'static] &'static [T], Vec<T>, |values| &*values.leak();
    [] &'static str, String, |text| &*text.leak();
    [] std::path::PathBuf, String, std::path::PathBuf::from;
    [] std::time::Duration, u32, |millis| std::time::Duration::from_millis(millis.into());
    [T: __RsfxGen] Box<T>, T, Box::new;
    [T: __RsfxGen] std::rc::Rc<T>, T, std::rc::Rc::new;
    [T: __RsfxGen] std::sync::Arc<T>, T, std::sync::Arc::new;
    [T: __RsfxGen] std::collections::VecDeque<T>, Vec<T>, std::collections::VecDeque::from;
    [T: __RsfxGen + Ord] std::collections::BTreeSet<T>, Vec<T>, |all| all.into_iter().collect();
    [T: __RsfxGen + Eq + std::hash::Hash] std::collections::HashSet<T>, Vec<T>, |all| all.into_iter().collect();
    [K: __RsfxGen + Ord, V: __RsfxGen] std::collections::BTreeMap<K, V>, Vec<(K, V)>, |all| all.into_iter().collect();
    [K: __RsfxGen + Eq + std::hash::Hash, V: __RsfxGen] std::collections::HashMap<K, V>, Vec<(K, V)>, |all| all.into_iter().collect();
}

impl<T: __RsfxGen> __RsfxGen for Option<T> {
    fn sample(inputs: &mut __RsfxInputs<'_>, attempt: usize) -> Option<__RsfxTree> {
        if inputs.depth > 4 { return Some(__RsfxTree::Seq(Vec::new())); }
        let value = T::sample(inputs, attempt);
        let none = inputs.below(4) == 0;
        Some(__RsfxTree::Seq(value.into_iter().filter(|_| !none).collect()))
    }
    fn shrink(tree: &__RsfxTree) -> Vec<__RsfxTree> {
        let Some(value) = tree.seq().first() else { return Vec::new() };
        let smaller = T::shrink(value).into_iter().map(|value| __RsfxTree::Seq(::std::vec![value]));
        std::iter::once(__RsfxTree::Seq(Vec::new())).chain(smaller).collect()
    }
    fn build(tree: &__RsfxTree) -> Option<Self> {
        match tree.seq().first() {
            Some(value) => T::build(value).map(Some),
            None => Some(None),
        }
    }
    fn show(tree: &__RsfxTree) -> String {
        tree.seq().first().map_or("None".to_string(), |value| ::std::format!("Some({})", T::show(value)))
    }
}

impl<T: __RsfxGen, E: __RsfxGen> __RsfxGen for Result<T, E> {
    fn sample(inputs: &mut __RsfxInputs<'_>, attempt: usize) -> Option<__RsfxTree> {
        let is_err = attempt == 1 || (attempt > 1 && inputs.below(3) == 0);
        let value = if is_err { E::sample(inputs, attempt)? } else { T::sample(inputs, attempt)? };
        Some(__RsfxTree::Ctor(is_err as usize, ::std::vec![value]))
    }
    fn shrink(tree: &__RsfxTree) -> Vec<__RsfxTree> { __rsfx_shrink_constructed::<Self>(tree, 2, &[&[T::shrink], &[E::shrink]]) }
    fn build(tree: &__RsfxTree) -> Option<Self> {
        match tree.ctor() {
            (0, [value]) => T::build(value).map(Ok),
            (_, [value]) => E::build(value).map(Err),
            _ => None,
        }
    }
    fn show(tree: &__RsfxTree) -> String {
        __rsfx_show_constructed(tree, &[("Ok", __RsfxForm::Call, &[T::show]), ("Err", __RsfxForm::Call, &[E::show])])
    }
}

impl __RsfxGen for std::io::Error {
    fn sample(inputs: &mut __RsfxInputs<'_>, attempt: usize) -> Option<__RsfxTree> {
        String::sample(inputs, attempt)
    }
    fn shrink(tree: &__RsfxTree) -> Vec<__RsfxTree> { String::shrink(tree) }
    fn build(tree: &__RsfxTree) -> Option<Self> {
        String::build(tree).map(std::io::Error::other)
    }
    fn show(tree: &__RsfxTree) -> String {
        ::std::format!("std::io::Error::other({})", String::show(tree))
    }
}

impl<T: __RsfxGen> __RsfxGen for Vec<T> {
    fn sample(inputs: &mut __RsfxInputs<'_>, attempt: usize) -> Option<__RsfxTree> {
        let len = inputs.len(attempt);
        let values = (0..len).map_while(|i| T::sample(inputs, attempt.saturating_add(i)));
        Some(__RsfxTree::Seq(values.collect()))
    }
    fn shrink(tree: &__RsfxTree) -> Vec<__RsfxTree> {
        let seq = tree.seq();
        if seq.is_empty() {
            return Vec::new();
        }
        let mut out = ::std::vec![Vec::new()];
        if seq.len() > 1 {
            let mid = seq.len() / 2;
            out.push(seq[..mid].to_vec());
            out.push(seq[mid..].to_vec());
            for i in 0..seq.len() {
                let mut without = seq.to_vec();
                without.remove(i);
                out.push(without);
            }
        }
        out.extend(__rsfx_shrink_parts(seq, |_, part| T::shrink(part)));
        out.into_iter().map(__RsfxTree::Seq).collect()
    }
    fn build(tree: &__RsfxTree) -> Option<Self> { tree.seq().iter().map(T::build).collect() }
    fn show(tree: &__RsfxTree) -> String {
        ::std::format!("[{}]", tree.seq().iter().map(T::show).collect::<Vec<_>>().join(", "))
    }
}

impl<T: __RsfxGen, const N: usize> __RsfxGen for [T; N] {
    fn sample(inputs: &mut __RsfxInputs<'_>, attempt: usize) -> Option<__RsfxTree> {
        let values: Option<Vec<__RsfxTree>> = (0..N).map(|_| T::sample(inputs, attempt)).collect();
        values.map(__RsfxTree::Seq)
    }
    fn shrink(tree: &__RsfxTree) -> Vec<__RsfxTree> {
        __rsfx_shrink_parts(tree.seq(), |_, part| T::shrink(part)).into_iter().map(__RsfxTree::Seq).collect()
    }
    fn build(tree: &__RsfxTree) -> Option<Self> { Vec::<T>::build(tree)?.try_into().ok() }
    fn show(tree: &__RsfxTree) -> String { Vec::<T>::show(tree) }
}

macro_rules! __rsfx_tuples {
    ($(($($of:ident $at:tt),*))*) => { $(
        impl<$($of: __RsfxGen),*> __RsfxGen for ($($of,)*) {
            fn sample(_inputs: &mut __RsfxInputs<'_>, _attempt: usize) -> Option<__RsfxTree> {
                Some(__RsfxTree::Seq(::std::vec![$($of::sample(_inputs, _attempt)?),*]))
            }
            fn shrink(tree: &__RsfxTree) -> Vec<__RsfxTree> {
                let shrinks: &[__RsfxShrink] = &[$($of::shrink),*];
                __rsfx_shrink_parts(tree.seq(), |at, part| shrinks[at](part)).into_iter().map(__RsfxTree::Seq).collect()
            }
            fn build(_tree: &__RsfxTree) -> Option<Self> { Some(($($of::build(_tree.seq().get($at)?)?,)*)) }
            fn show(_tree: &__RsfxTree) -> String {
                let shown: Vec<String> = ::std::vec![$($of::show(&_tree.seq()[$at])),*];
                if shown.len() == 1 { ::std::format!("({},)", shown[0]) } else { ::std::format!("({})", shown.join(", ")) }
            }
        }
    )* };
}
__rsfx_tuples!(() (A 0) (A 0, B 1) (A 0, B 1, C 2) (A 0, B 1, C 2, D 3) (A 0, B 1, C 2, D 3, E 4) (A 0, B 1, C 2, D 3, E 4, F 5));

/// A generated function argument: it returns the same value for the same arguments, as far as
/// their `Debug` output distinguishes them.
pub(crate) struct __RsfxFn<R> {
    /// `None`: it is a constant function.
    seed: Option<u64>,
    /// The value it returns if none can be generated from the arguments.
    fallback: __RsfxTree,
    of: std::marker::PhantomData<fn() -> R>,
}

impl<R: __RsfxGen> __RsfxFn<R> {
    pub(crate) fn call(&self, keys: &[String]) -> R {
        let other = self.seed.and_then(|seed| {
            let mut hash = seed;
            for byte in keys.iter().flat_map(|key| key.bytes().chain([0xff])) {
                hash = (hash ^ u64::from(byte)).wrapping_mul(0x0000_0100_0000_01B3);
            }
            let mut inputs = __RsfxInputs::new(hash, &[], &[], &[]);
            // A large depth keeps the return value small.
            inputs.depth = 2;
            R::build(&R::sample(&mut inputs, 9)?)
        });
        other.or_else(|| R::build(&self.fallback)).unwrap_or_else(|| ::std::unreachable!("this value was constructed before"))
    }
}

impl<R: __RsfxGen> __RsfxGen for __RsfxFn<R> {
    fn sample(inputs: &mut __RsfxInputs<'_>, attempt: usize) -> Option<__RsfxTree> {
        let fallback = R::sample(inputs, attempt)?;
        let is_same = attempt < 2 || inputs.below(4) == 0;
        let seed = (!is_same).then(|| __RsfxTree::Int(inputs.rng.next_u64().into()));
        Some(__RsfxTree::Seq(std::iter::once(fallback).chain(seed).collect()))
    }
    fn shrink(tree: &__RsfxTree) -> Vec<__RsfxTree> {
        match tree.seq() {
            [value] => R::shrink(value).into_iter().map(|value| __RsfxTree::Seq(::std::vec![value])).collect(),
            [value, _] => ::std::vec![__RsfxTree::Seq(::std::vec![value.clone()])],
            _ => Vec::new(),
        }
    }
    fn build(tree: &__RsfxTree) -> Option<Self> {
        let (fallback, seed) = match tree.seq() {
            [fallback] => (fallback, None),
            [fallback, __RsfxTree::Int(seed)] => (fallback, Some(*seed as u64)),
            _ => return None,
        };
        R::build(fallback)?;
        Some(Self { seed, fallback: fallback.clone(), of: std::marker::PhantomData })
    }
    fn show(tree: &__RsfxTree) -> String {
        match tree.seq() {
            [value] => ::std::format!("|..| {}", R::show(value)),
            _ => "|..| /* a different value for other arguments */".to_string(),
        }
    }
}

/// The key that distinguishes an argument of a generated function: its `Debug` output, if any.
pub(crate) struct __RsfxKey<'a, T: ?Sized>(pub(crate) &'a T);
pub(crate) trait __RsfxDebugKey { fn key(&self) -> String; }
impl<T: ?Sized + std::fmt::Debug> __RsfxDebugKey for &__RsfxKey<'_, T> {
    fn key(&self) -> String { ::std::format!("{:?}", self.0) }
}
pub(crate) trait __RsfxPlainKey { fn key(&self) -> String; }
impl<T: ?Sized> __RsfxPlainKey for __RsfxKey<'_, T> {
    fn key(&self) -> String { String::new() }
}

/// A `#[mock]` type of the program that serves as the handler of an effect: `T` is the effect.
pub(crate) struct __RsfxMock {
    id: usize,
    pub(crate) arg: __RsfxArg,
    /// `fn(&__RsfxTree) -> Option<Box<T>>`
    build: Box<dyn std::any::Any + Send + Sync>,
}

static __RSFX_MOCKS: std::sync::OnceLock<Vec<__RsfxMock>> = std::sync::OnceLock::new();

pub(crate) fn __rsfx_mocked<T: ?Sized + 'static>(id: usize, arg: __RsfxArg, build: fn(&__RsfxTree) -> Option<Box<T>>) -> __RsfxMock {
    __RsfxMock { id, arg, build: Box::new(build) }
}

/// `None` if `#[cfg]` excludes it.
pub(crate) fn __rsfx_mock(id: usize) -> Option<&'static __RsfxMock> {
    __RSFX_MOCKS.get()?.iter().find(|mock| mock.id == id)
}

/// What a runner returns if `#[cfg]` excludes a mock that it needs.
pub(crate) fn __rsfx_no_mock() -> __RsfxRan {
    Err("its mock is excluded by `#[cfg]`".to_string())
}

pub(crate) fn __rsfx_mock_value<T: ?Sized + 'static>(id: usize, tree: &__RsfxTree) -> Option<Box<T>> {
    let build = __rsfx_mock(id)?.build.downcast_ref::<fn(&__RsfxTree) -> Option<Box<T>>>()?;
    build(tree)
}

/// An argument of a tested property.
#[derive(Clone, Copy)]
pub(crate) struct __RsfxArg {
    name: &'static str,
    /// The name of its type, however the program writes it.
    ty: &'static str,
    sample: fn(&mut __RsfxInputs<'_>, usize) -> Option<__RsfxTree>,
    shrink: __RsfxShrink,
    show: fn(&__RsfxTree) -> String,
}

/// `T` is the type of the argument; arguments of the same `T` may be shrunk together.
pub(crate) fn __rsfx_arg<T: __RsfxGen>(name: &'static str) -> __RsfxArg {
    __RsfxArg { name, ty: std::any::type_name::<T>(), sample: T::sample, shrink: T::shrink, show: T::show }
}

/// A property to test, and how to test it.
pub(crate) struct __RsfxProperty<'a> {
    pub(crate) name: &'a str,
    pub(crate) cases: usize,
    pub(crate) seed: u64,
    pub(crate) ints: &'a [i128],
    pub(crate) wide_ints: &'a [u128],
    pub(crate) floats: &'a [f64],
    /// Its `requires` clauses, as written.
    pub(crate) requires: &'a str,
    /// Whether it is a `#[property]`.
    pub(crate) is_property: bool,
    pub(crate) kind: __RsfxKind,
    pub(crate) args: &'a [__RsfxArg],
    pub(crate) satisfies_requires: &'a dyn Fn(&[__RsfxTree]) -> bool,
    /// The coverage sites in it, each with its line and its predecessor.
    pub(crate) sites: &'a [(&'static str, usize, Option<&'static str>)],
    pub(crate) covers: &'a [__RsfxCover],
    /// `None`: the property discards these inputs.
    pub(crate) check: &'a dyn Fn(u64, &[__RsfxTree]) -> Option<bool>,
}

/// A `covers` condition, which at least one case has to meet.
pub(crate) struct __RsfxCover {
    pub(crate) id: &'static str,
    /// The clause as written, with the `covers` keyword and without it.
    pub(crate) clause: &'static str,
    pub(crate) expr: &'static str,
    pub(crate) line: usize,
}

/// Evaluates a `covers` condition when the function returns.
pub(crate) fn __rsfx_cover(id: &'static str, condition: impl FnOnce() -> bool) {
    // The condition may call a function with its own `covers`: hold no borrow while it runs.
    let seen = __rsfx_caught(condition);
    __RSFX_COVERED.with(|covered| {
        let mut covered = covered.borrow_mut();
        match seen {
            Some(true) => { covered.entry(id).or_insert(true); }
            Some(false) => {}
            // A case in which it panicked does not meet it, whatever other calls return.
            None => { covered.insert(id, false); }
        }
    });
}

/// For each `covers`: the number of cases that met it, and the number in which it panicked.
type __RsfxCovered = std::collections::BTreeMap<&'static str, (usize, usize)>;

/// The note appended to a `covers` that panicked.
fn __rsfx_panic_note(cases: usize) -> String {
    if cases == 0 { String::new() } else { ::std::format!(" (it panicked in {cases})") }
}

/// Lists the `covers` that no case met; empty if every one was met.
fn __rsfx_uncovered(property: &__RsfxProperty<'_>, covered: &__RsfxCovered) -> String {
    let of = |cover: &__RsfxCover| covered.get(cover.id).copied().unwrap_or((0, 0));
    let never = property.covers.iter().filter(|cover| of(cover).0 == 0);
    let never = never.map(|cover| ::std::format!("`{}` (line {}){}", cover.clause, cover.line, __rsfx_panic_note(of(cover).1)));
    never.collect::<Vec<_>>().join(", ")
}

/// Formats the number of cases that met each `covers`, to end an output line; empty without `covers`.
fn __rsfx_covered(property: &__RsfxProperty<'_>, covered: &__RsfxCovered) -> String {
    if property.covers.is_empty() { return String::new(); }
    let counts = property.covers.iter().enumerate().map(|(at, cover)| {
        let (met, panics) = covered.get(cover.id).copied().unwrap_or((0, 0));
        let unit = if at == 0 { " cases" } else { "" };
        ::std::format!("`{}` in {met}{unit}{}", cover.expr, __rsfx_panic_note(panics))
    });
    ::std::format!("; covered {}", counts.collect::<Vec<_>>().join(", "))
}

pub(crate) fn __rsfx_hit(site: &'static str) {
    __RSFX_HIT.with(|hit| hit.borrow_mut().insert(site));
}

/// Records whether a function that returns `Result` or `Option` succeeded: `failure` is `Err` or
/// `None`.
pub(crate) fn __rsfx_outcome(is_success: bool, failure: &'static str) {
    __RSFX_OUTCOME.with(|outcome| outcome.set((!is_success).then_some(failure)));
}

/// Reports the sites that no case, or less than 1% of the cases, reached: of consecutive sites,
/// only the first.
fn __rsfx_unreached(property: &__RsfxProperty<'_>, hits: &std::collections::BTreeMap<&str, usize>, all: usize) -> String {
    let of = |site: &str| hits.get(site).copied().unwrap_or(0);
    let (mut never, mut rarely) = (Vec::new(), Vec::new());
    for (site, line, predecessor) in property.sites {
        let before = predecessor.map_or(all, of);
        match of(site) {
            0 if before > 0 => never.push(line.to_string()),
            some if some > 0 && some * 100 < all && before * 100 >= all => rarely.push(::std::format!("{line} ({some} {})", if some == 1 { "case" } else { "cases" })),
            _ => {}
        }
    }
    let lines = |which: &[String]| if which.len() == 1 { ("line", "was") } else { ("lines", "were") };
    let mut report = String::new();
    if !never.is_empty() {
        let (noun, verb) = lines(&never);
        report.push_str(&::std::format!("; {noun} {} {verb} not covered by any case", never.join(", ")));
    }
    if !rarely.is_empty() {
        let (noun, _) = lines(&rarely);
        report.push_str(&::std::format!("; covered by few cases: {noun} {}", rarely.join(", ")));
    }
    report
}

/// Tests a property: `Ok(true)` if it passed on every case; `Err` with why it is skipped.
pub(crate) fn __rsfx_test(property: &__RsfxProperty<'_>) -> __RsfxRan {
    let &__RsfxProperty { name, cases, seed, .. } = property;
    // Clear the state that another property left on this thread.
    __RSFX_TEXT_FORMATS.with(|formats| formats.borrow_mut().clear());
    __RSFX_SIMPLEST.with(|all| all.borrow_mut().clear());
    let mut rng = __RsfxRng::new(seed);
    let mut passed = 0usize;
    // The cases for which inputs were generated, and the calls that failed in the others.
    let mut generated = 0usize;
    // The cases that the property discarded.
    let mut discarded = 0usize;
    let mut failed_call = "";
    let mut hits = std::collections::BTreeMap::new();
    // The number of cases that returned `Err` or `None`, and which of the two.
    let mut failures = (0usize, "");
    let mut covered = __RsfxCovered::new();
    for attempt in 0..cases.saturating_mul(50) {
        if passed >= cases || (generated == 0 && attempt >= 100) { break; }
        let case = rng.next_u64();
        let mut inputs = __RsfxInputs::new(case, property.ints, property.wide_ints, property.floats);
        let trees: Option<Vec<__RsfxTree>> = property.args.iter().map(|arg| (arg.sample)(&mut inputs, attempt)).collect();
        let Some(mut trees) = trees else {
            failed_call = inputs.failed_call;
            continue;
        };
        generated += 1;
        if !(property.satisfies_requires)(&trees) { continue; }
        __RSFX_HIT.with(|hit| hit.borrow_mut().clear());
        __RSFX_COVERED.with(|met| met.borrow_mut().clear());
        __RSFX_OUTCOME.with(|outcome| outcome.set(None));
        let verdict = (property.check)(case, &trees);
        __RSFX_HIT.with(|hit| hit.borrow().iter().for_each(|place| *hits.entry(*place).or_insert(0) += 1));
        match verdict {
            Some(true) => {
                passed += 1;
                if let Some(failure) = __RSFX_OUTCOME.with(|outcome| outcome.get()) { failures = (failures.0 + 1, failure); }
                __RSFX_COVERED.with(|met| {
                    for (id, is_met) in met.borrow().iter() {
                        let (met, panics) = covered.entry(*id).or_insert((0, 0));
                        if *is_met { *met += 1 } else { *panics += 1 }
                    }
                });
                continue;
            }
            None => { discarded += 1; continue; }
            Some(false) => {}
        }
        __rsfx_shrink(property, case, &mut trees);
        // Run it again to record the panic message of the minimal counterexample.
        (property.check)(case, &trees);
        let shown = property.args.iter().zip(&trees).map(|(arg, tree)| ::std::format!("{}={}", arg.name, (arg.show)(tree)));
        let shown = shown.collect::<Vec<_>>().join(", ");
        __rsfx_report(true, ::std::format!("FAILED {name} (seed={case}, minimal counterexample: {shown}): {}", __rsfx_panic_message()));
        return Ok(false);
    }
    // A property without a single checked case did not pass.
    if passed == 0 {
        let reason = if cases == 0 {
            "0 cases were requested".to_string()
        } else if generated == 0 && !failed_call.is_empty() {
            ::std::format!("every {failed_call} failed on the generated inputs")
        } else if discarded > 0 {
            ::std::format!("the property discarded all {discarded} inputs it was called with (it returned `None`)")
        } else {
            ::std::format!("no generated input satisfies its `requires` ({})", property.requires)
        };
        // Without `#[property]` and `covers`, it is only skipped.
        if !property.is_property && property.covers.is_empty() { return Err(reason); }
        __rsfx_report(true, ::std::format!("NOT TESTED {name}: {reason}"));
        return Ok(false);
    }
    let mut unreached = __rsfx_unreached(property, &hits, passed + discarded);
    if failures.0 == passed {
        unreached.push_str(&::std::format!("; it returned `{}` in every case", failures.1));
    }
    let (label, smoke_note) = match property.kind {
        __RsfxKind::Verified => ("PASS", ""),
        __RsfxKind::Smoke => ("SMOKE", "; no contract asserted"),
    };
    let ran = if passed < cases {
        let what = if discarded > 0 { "were not discarded" } else { "satisfied its `requires`" };
        ::std::format!("only {passed} of {cases} cases {what}, base_seed={seed}")
    } else {
        ::std::format!("{passed} cases, base_seed={seed}")
    };
    let uncovered = __rsfx_uncovered(property, &covered);
    if !uncovered.is_empty() {
        __rsfx_report(true, ::std::format!("UNCOVERED {name} ({ran}): no case met {uncovered}{unreached}"));
        return Ok(false);
    }
    let covered = __rsfx_covered(property, &covered);
    __rsfx_report(false, ::std::format!("{label} {name} ({ran}{smoke_note}){unreached}{covered}"));
    Ok(true)
}

/// Shrinks the inputs while they still fail: texts that occur more than once, then each argument,
/// then pairs of equal arguments of the same type together.
fn __rsfx_shrink(property: &__RsfxProperty<'_>, case: u64, trees: &mut Vec<__RsfxTree>) {
    let args = property.args;
    let mut sets: Vec<Vec<usize>> = (0..args.len()).map(|at| ::std::vec![at]).collect();
    for one in 0..args.len() {
        sets.extend((one + 1..args.len()).filter(|other| args[*other].ty == args[one].ty).map(|other| ::std::vec![one, other]));
    }
    // The budget for candidates, counted by their total size.
    let mut budget = 1_000_000usize;
    for _ in 0..1000 {
        let mut shrunk = false;
        // A text that occurs in several places may be one identifier: shrink all occurrences together.
        let mut texts = Vec::new();
        trees.iter().for_each(|one| one.texts(&mut texts));
        let mut texts: Vec<String> = texts.into_iter().cloned().collect();
        texts.sort();
        let shared: Vec<String> = texts.chunk_by(|a, b| a == b).filter(|same| same.len() > 1).map(|same| same[0].clone()).collect();
        for text in shared {
            for smaller in String::shrink(&__RsfxTree::Text(text.clone())) {
                let __RsfxTree::Text(smaller) = smaller else { continue };
                let with: Vec<__RsfxTree> = trees.iter().map(|one| one.with_text(&text, &smaller)).collect();
                let size = 1 + with.iter().map(__RsfxTree::size).sum::<usize>();
                if budget < size { return; }
                budget -= size;
                if (property.satisfies_requires)(&with) && (property.check)(case, &with) == Some(false) {
                    *trees = with;
                    shrunk = true;
                    break;
                }
            }
        }
        for set in &sets {
            if set.iter().any(|at| trees[*at] != trees[set[0]]) { continue; }
            for smaller in (args[set[0]].shrink)(&trees[set[0]]) {
                let mut with = trees.clone();
                for at in set { with[*at] = smaller.clone(); }
                let size = 1 + with.iter().map(__RsfxTree::size).sum::<usize>();
                if budget < size { return; }
                budget -= size;
                if (property.satisfies_requires)(&with) && (property.check)(case, &with) == Some(false) {
                    *trees = with;
                    shrunk = true;
                    break;
                }
            }
        }
        if !shrunk { break; }
    }
}
