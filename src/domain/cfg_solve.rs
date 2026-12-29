//! Finds predicates that can hold together.
//!
//! What is known of them (a target, a `compile_error!`, a feature with those it switches on) is
//! kept as clauses, of each of which one part has to be so. To look for a way is to settle one
//! predicate after the other, to take what follows from it at once, and to go back to the last one
//! that was free where a clause has no part left. So what cannot be is known not to be, and is not
//! only what was not found, unless the search is given up: [`Found::GivenUp`].

use std::cell::Cell;
use std::collections::BTreeMap;

use crate::domain::cfg::{Atom, Pred};

/// A predicate, or something made of some, that is so or is not.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Lit {
    of: usize,
    is: bool,
}

impl Lit {
    pub fn new(of: usize, is: bool) -> Self {
        Self { of, is }
    }

    pub fn not(self) -> Self {
        Self::new(self.of, !self.is)
    }

    /// Whether it is so where these are.
    pub fn holds(self, values: &[bool]) -> bool {
        values[self.of] == self.is
    }

    fn index(self) -> usize {
        self.of * 2 + usize::from(self.is)
    }
}

/// What came of a search.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Found {
    /// The value of each predicate, in the order they were given in, and of what is made of them.
    Way(Vec<bool>),
    /// There is no way.
    None,
    /// It would take too long.
    GivenUp,
}

pub struct Solver {
    /// By number: the predicates first, then what is made of them.
    count: usize,
    atoms: BTreeMap<Atom, usize>,
    made: BTreeMap<Pred, Lit>,
    clauses: Vec<Vec<Lit>>,
    /// The clauses that each has a part in.
    within: Vec<Vec<usize>>,
    /// What is so in every way (`None`: there is no way).
    settled: Option<Vec<Option<bool>>>,
    /// How often a search may still go back.
    effort: Cell<usize>,
}

impl Solver {
    pub fn new(atoms: &[Atom]) -> Self {
        /// For all searches together.
        const EFFORT: usize = 50_000;
        let numbered = atoms.iter().cloned().enumerate();
        Self {
            count: atoms.len(),
            atoms: numbered.map(|(at, atom)| (atom, at)).collect(),
            made: BTreeMap::new(),
            clauses: Vec::new(),
            within: vec![Vec::new(); atoms.len() * 2],
            settled: Some(vec![None; atoms.len()]),
            effort: Cell::new(EFFORT),
        }
    }

    /// Whether there is nothing left to search with.
    pub fn is_spent(&self) -> bool {
        self.effort.get() == 0
    }

    /// One that nothing is known of.
    pub fn another(&mut self) -> Lit {
        self.within.extend([Vec::new(), Vec::new()]);
        if let Some(settled) = &mut self.settled {
            settled.push(None);
        }
        self.count += 1;
        Lit::new(self.count - 1, true)
    }

    /// What is so where a predicate holds, and nowhere else.
    pub fn of(&mut self, pred: &Pred) -> Lit {
        if let Pred::Is(atom) = pred
            && let Some(at) = self.atoms.get(atom)
        {
            return Lit::new(*at, true);
        }
        if let Pred::Not(one) = pred {
            return self.of(one).not();
        }
        if let Some(lit) = self.made.get(pred) {
            return *lit;
        }
        let lit = match pred {
            Pred::Any(all) => {
                let parts: Vec<Lit> = all.iter().map(|one| self.of(one)).collect();
                self.any(&parts)
            }
            Pred::All(all) => {
                let parts: Vec<Lit> = all.iter().map(|one| self.of(one).not()).collect();
                self.any(&parts).not()
            }
            Pred::Is(_) | Pred::Not(_) => self.another(),
        };
        self.made.insert(pred.clone(), lit);
        lit
    }

    /// What is so where one of these is, and nowhere else.
    pub fn any(&mut self, parts: &[Lit]) -> Lit {
        if let [one] = parts {
            return *one;
        }
        let whole = self.another();
        for part in parts {
            self.one_of(&[part.not(), whole]);
        }
        self.one_of(&[parts, &[whole.not()]].concat());
        whole
    }

    /// Say that one of these is so in every way.
    pub fn one_of(&mut self, parts: &[Lit]) {
        for part in parts {
            self.within[part.index()].push(self.clauses.len());
        }
        self.clauses.push(parts.to_vec());
        // What follows from it alone.
        let Some(settled) = self.settled.take() else {
            return;
        };
        let mut search = Search::new(self, settled);
        let is_fine = match search.left_of(self.clauses.len() - 1) {
            Clause::Broken => false,
            Clause::One(lit) => search.take(lit),
            Clause::Fine => true,
        };
        let values = search.values;
        self.settled = is_fine.then_some(values);
    }

    /// A way in which all of these are so. What is free goes as `prefer` says, which is given what is
    /// settled so far.
    pub fn find(&self, held: &[Lit], prefer: &dyn Fn(&[Option<bool>], usize) -> bool) -> Found {
        /// How often one search may go back.
        const MOST: usize = 4_000;
        let Some(settled) = &self.settled else {
            return Found::None;
        };
        let mut search = Search::new(self, settled.clone());
        if !held.iter().all(|lit| search.take(*lit)) {
            return Found::None;
        }
        // What was tried, with how much was settled before.
        let mut tried: Vec<(usize, Lit)> = Vec::new();
        let mut went_back = 0;
        let mut from = 0;
        loop {
            let open = search.values[from..].iter().position(Option::is_none);
            let Some(next) = open.map(|at| from + at) else {
                return Found::Way(search.values.into_iter().flatten().collect());
            };
            from = next;
            let lit = Lit::new(next, prefer(&search.values, next));
            tried.push((search.order.len(), lit));
            let mut is_fine = search.take(lit);
            while !is_fine {
                let Some((before, lit)) = tried.pop() else {
                    return Found::None;
                };
                // With what was tried before it, it is the other way round.
                search.forget(before);
                went_back += 1;
                if went_back > MOST || self.effort.get() == 0 {
                    return Found::GivenUp;
                }
                self.effort.set(self.effort.get() - 1);
                is_fine = search.take(lit.not());
                from = 0;
            }
        }
    }
}

enum Clause {
    /// One part is so, or more than one may be.
    Fine,
    /// This has to be so.
    One(Lit),
    Broken,
}

struct Search<'a> {
    solver: &'a Solver,
    values: Vec<Option<bool>>,
    /// Those that were settled, in their order.
    order: Vec<usize>,
}

impl<'a> Search<'a> {
    fn new(solver: &'a Solver, values: Vec<Option<bool>>) -> Self {
        Self {
            solver,
            values,
            order: Vec::new(),
        }
    }

    /// Settle one, and all that follows. Whether that can be.
    fn take(&mut self, lit: Lit) -> bool {
        let mut left = vec![lit];
        while let Some(lit) = left.pop() {
            match self.values[lit.of] {
                Some(is) if is == lit.is => continue,
                Some(_) => return false,
                None => {}
            }
            self.values[lit.of] = Some(lit.is);
            self.order.push(lit.of);
            for clause in &self.solver.within[lit.not().index()] {
                match self.left_of(*clause) {
                    Clause::Fine => {}
                    Clause::One(lit) => left.push(lit),
                    Clause::Broken => return false,
                }
            }
        }
        true
    }

    fn left_of(&self, clause: usize) -> Clause {
        let mut open = None;
        for lit in &self.solver.clauses[clause] {
            match self.values[lit.of] {
                Some(is) if is == lit.is => return Clause::Fine,
                Some(_) => {}
                None if open.is_some_and(|other| other != *lit) => return Clause::Fine,
                None => open = Some(*lit),
            }
        }
        open.map_or(Clause::Broken, Clause::One)
    }

    fn forget(&mut self, before: usize) {
        for of in self.order.drain(before..) {
            self.values[of] = None;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::cfg::On;

    fn atoms(count: usize) -> Vec<Atom> {
        (0..count)
            .map(|nth| Atom::new(&format!("a{nth}"), None))
            .collect()
    }

    /// A predicate of these, made of what `next` gives.
    fn pred(atoms: &[Atom], next: &mut dyn FnMut(usize) -> usize, depth: usize) -> Pred {
        match if depth == 0 { 0 } else { next(5) } {
            0 | 1 => Pred::Is(atoms[next(atoms.len())].clone()),
            2 => Pred::Not(Box::new(pred(atoms, next, depth - 1))),
            kind => {
                let count = next(4);
                let parts = (0..count).map(|_| pred(atoms, next, depth - 1)).collect();
                match kind {
                    3 => Pred::All(parts),
                    _ => Pred::Any(parts),
                }
            }
        }
    }

    #[test]
    fn a_way_is_found_where_there_is_one_and_nowhere_else() {
        const COUNT: usize = 6;
        let atoms = atoms(COUNT);
        let mut seed = 7u64;
        let mut next = |sides: usize| {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            (seed >> 33) as usize % sides
        };
        let (mut some, mut none) = (0, 0);
        for _ in 0..2_000 {
            let known: Vec<Pred> = (0..next(6)).map(|_| pred(&atoms, &mut next, 3)).collect();
            let asked = pred(&atoms, &mut next, 3);
            let bits = next(1 << COUNT);
            let mut solver = Solver::new(&atoms);
            for one in &known {
                let lit = solver.of(one);
                solver.one_of(&[lit]);
            }
            let lit = solver.of(&asked);
            let found = solver.find(&[lit], &|_, at| bits >> (at % COUNT) & 1 == 1);

            let on = |bits: usize| -> On {
                let there = (0..COUNT).filter(|at| bits >> at & 1 == 1);
                there.map(|at| atoms[at].clone()).collect()
            };
            let is_way = |on: &On| asked.holds(on) && known.iter().all(|one| one.holds(on));
            match found {
                Found::Way(values) => {
                    let bits = (0..COUNT).filter(|at| values[*at]);
                    let on = on(bits.map(|at| 1 << at).sum());
                    assert!(is_way(&on), "{known:?} {asked:?}: {on:?}");
                    assert!(lit.holds(&values));
                    some += 1;
                }
                Found::None => {
                    assert!(!(0..1 << COUNT).any(|bits| is_way(&on(bits))));
                    none += 1;
                }
                Found::GivenUp => panic!("six predicates are few"),
            }
        }
        assert!(
            some > 300 && none > 300,
            "{some} with a way, {none} without"
        );
    }

    #[test]
    fn what_is_preferred_is_taken_where_it_can_be() {
        let atoms = atoms(30);
        let mut solver = Solver::new(&atoms);
        let all: Vec<Lit> = (0..30).map(|at| Lit::new(at, true)).collect();
        // One of them, and no two.
        solver.one_of(&all);
        for (nth, one) in all.iter().enumerate() {
            for other in &all[nth + 1..] {
                solver.one_of(&[one.not(), other.not()]);
            }
        }
        for is in [true, false] {
            let Found::Way(values) = solver.find(&[], &|_, _| is) else {
                panic!("there are thirty ways");
            };
            assert_eq!(values.iter().filter(|is| **is).count(), 1);
        }
        assert_eq!(solver.find(&[all[3], all[7]], &|_, _| true), Found::None);
        // Of a predicate that is not one of them, both are open.
        let other = solver.of(&Pred::Is(Atom::new("other", None)));
        for one in [other, other.not()] {
            let found = solver.find(&[one, all[2]], &|_, _| false);
            assert!(matches!(found, Found::Way(values) if values[2] && one.holds(&values)));
        }
    }

    #[test]
    fn a_search_that_takes_too_long_is_given_up() {
        // Ten things in nine places, no two in one: only trying tells that it cannot be.
        const PLACES: usize = 9;
        let atoms = atoms((PLACES + 1) * PLACES);
        let mut solver = Solver::new(&atoms);
        let at = |thing: usize, place: usize| Lit::new(thing * PLACES + place, true);
        for thing in 0..=PLACES {
            solver.one_of(
                &(0..PLACES)
                    .map(|place| at(thing, place))
                    .collect::<Vec<_>>(),
            );
            for other in 0..thing {
                for place in 0..PLACES {
                    solver.one_of(&[at(thing, place).not(), at(other, place).not()]);
                }
            }
        }
        assert_eq!(solver.find(&[], &|_, _| true), Found::GivenUp);
    }
}
