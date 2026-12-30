//! A small SAT solver that finds values of `cfg` predicates that are consistent.
//!
//! The constraints (the targets, each `compile_error!`, the feature implications) are clauses. The
//! search decides one variable at a time, applies unit propagation, and on a conflict backtracks to
//! the last decision (DPLL). So unsatisfiability is proved, not inferred from a failed search,
//! unless the search exceeds its budget: [`SolveResult::Unknown`].

use std::cell::Cell;
use std::collections::BTreeMap;

use crate::domain::cfg::{Atom, Pred};

/// A literal: a variable, or its negation. A variable is a predicate or an auxiliary variable.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Lit {
    var: usize,
    value: bool,
}

impl Lit {
    pub fn new(var: usize, value: bool) -> Self {
        Self { var, value }
    }

    pub fn not(self) -> Self {
        Self::new(self.var, !self.value)
    }

    /// Whether the literal is true under these values.
    pub fn holds(self, values: &[bool]) -> bool {
        values[self.var] == self.value
    }

    fn index(self) -> usize {
        self.var * 2 + usize::from(self.value)
    }
}

/// The result of a search.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SolveResult {
    /// Satisfiable: the value of each variable, the predicates first, in the order they were given.
    Sat(Vec<bool>),
    /// Unsatisfiable.
    Unsat,
    /// The search exceeded its budget.
    Unknown,
}

pub struct Solver {
    /// The number of variables: the predicates first, then the auxiliary ones.
    num_vars: usize,
    atoms: BTreeMap<Atom, usize>,
    encoded: BTreeMap<Pred, Lit>,
    clauses: Vec<Vec<Lit>>,
    /// For each literal, the clauses that contain it.
    occurrences: Vec<Vec<usize>>,
    /// The values that the clauses imply (`None`: unsatisfiable).
    fixed: Option<Vec<Option<bool>>>,
    /// The number of backtracks that remain.
    budget: Cell<usize>,
}

impl Solver {
    pub fn new(atoms: &[Atom]) -> Self {
        /// The budget for all searches together.
        const TOTAL_BACKTRACKS: usize = 50_000;
        let numbered = atoms.iter().cloned().enumerate();
        Self {
            num_vars: atoms.len(),
            atoms: numbered.map(|(at, atom)| (atom, at)).collect(),
            encoded: BTreeMap::new(),
            clauses: Vec::new(),
            occurrences: vec![Vec::new(); atoms.len() * 2],
            fixed: Some(vec![None; atoms.len()]),
            budget: Cell::new(TOTAL_BACKTRACKS),
        }
    }

    /// Whether the backtracking budget is exhausted.
    pub fn is_exhausted(&self) -> bool {
        self.budget.get() == 0
    }

    /// A new unconstrained variable.
    pub fn new_var(&mut self) -> Lit {
        self.occurrences.extend([Vec::new(), Vec::new()]);
        if let Some(fixed) = &mut self.fixed {
            fixed.push(None);
        }
        self.num_vars += 1;
        Lit::new(self.num_vars - 1, true)
    }

    /// The literal that is true exactly when the predicate holds.
    pub fn encode(&mut self, pred: &Pred) -> Lit {
        if let Pred::Is(atom) = pred
            && let Some(at) = self.atoms.get(atom)
        {
            return Lit::new(*at, true);
        }
        if let Pred::Not(one) = pred {
            return self.encode(one).not();
        }
        if let Some(lit) = self.encoded.get(pred) {
            return *lit;
        }
        let lit = match pred {
            Pred::Any(all) => {
                let parts: Vec<Lit> = all.iter().map(|one| self.encode(one)).collect();
                self.encode_or(&parts)
            }
            Pred::All(all) => {
                let parts: Vec<Lit> = all.iter().map(|one| self.encode(one).not()).collect();
                self.encode_or(&parts).not()
            }
            Pred::Is(_) | Pred::Not(_) => self.new_var(),
        };
        self.encoded.insert(pred.clone(), lit);
        lit
    }

    /// The literal that is true exactly when one of these is.
    pub fn encode_or(&mut self, parts: &[Lit]) -> Lit {
        if let [one] = parts {
            return *one;
        }
        let output = self.new_var();
        for part in parts {
            self.add_clause(&[part.not(), output]);
        }
        self.add_clause(&[parts, &[output.not()]].concat());
        output
    }

    /// Adds a clause: at least one of these literals is true.
    pub fn add_clause(&mut self, parts: &[Lit]) {
        for part in parts {
            self.occurrences[part.index()].push(self.clauses.len());
        }
        self.clauses.push(parts.to_vec());
        // Propagate what the new clause implies.
        let Some(fixed) = self.fixed.take() else {
            return;
        };
        let mut search = Search::new(self, fixed);
        let is_consistent = match search.state_of(self.clauses.len() - 1) {
            ClauseState::Conflict => false,
            ClauseState::Unit(lit) => search.assign(lit),
            ClauseState::Open => true,
        };
        let values = search.values;
        self.fixed = is_consistent.then_some(values);
    }

    /// Searches for values that make all of these assumptions true. `prefer` chooses the value to
    /// try first for a variable, given the values assigned so far.
    pub fn solve(
        &self,
        assumptions: &[Lit],
        prefer: &dyn Fn(&[Option<bool>], usize) -> bool,
    ) -> SolveResult {
        /// The backtracking limit of one search.
        const MAX_BACKTRACKS: usize = 4_000;
        let Some(fixed) = &self.fixed else {
            return SolveResult::Unsat;
        };
        let mut search = Search::new(self, fixed.clone());
        if !assumptions.iter().all(|lit| search.assign(*lit)) {
            return SolveResult::Unsat;
        }
        // Each decision, with the length of the trail before it.
        let mut decisions: Vec<(usize, Lit)> = Vec::new();
        let mut backtracks = 0;
        let mut start = 0;
        loop {
            let open = search.values[start..].iter().position(Option::is_none);
            let Some(next) = open.map(|at| start + at) else {
                return SolveResult::Sat(search.values.into_iter().flatten().collect());
            };
            start = next;
            let lit = Lit::new(next, prefer(&search.values, next));
            decisions.push((search.trail.len(), lit));
            let mut is_consistent = search.assign(lit);
            while !is_consistent {
                let Some((before, lit)) = decisions.pop() else {
                    return SolveResult::Unsat;
                };
                // The decisions before it now imply the opposite value.
                search.undo_to(before);
                backtracks += 1;
                if backtracks > MAX_BACKTRACKS || self.budget.get() == 0 {
                    return SolveResult::Unknown;
                }
                self.budget.set(self.budget.get() - 1);
                is_consistent = search.assign(lit.not());
                start = 0;
            }
        }
    }
}

enum ClauseState {
    /// Satisfied, or at least two literals are unassigned.
    Open,
    /// A unit clause: this literal must be true.
    Unit(Lit),
    Conflict,
}

struct Search<'a> {
    solver: &'a Solver,
    values: Vec<Option<bool>>,
    /// The assigned variables, in order of assignment.
    trail: Vec<usize>,
}

impl<'a> Search<'a> {
    fn new(solver: &'a Solver, values: Vec<Option<bool>>) -> Self {
        Self {
            solver,
            values,
            trail: Vec::new(),
        }
    }

    /// Assigns a literal and propagates. Returns false on a conflict.
    fn assign(&mut self, lit: Lit) -> bool {
        let mut left = vec![lit];
        while let Some(lit) = left.pop() {
            match self.values[lit.var] {
                Some(value) if value == lit.value => continue,
                Some(_) => return false,
                None => {}
            }
            self.values[lit.var] = Some(lit.value);
            self.trail.push(lit.var);
            for clause in &self.solver.occurrences[lit.not().index()] {
                match self.state_of(*clause) {
                    ClauseState::Open => {}
                    ClauseState::Unit(lit) => left.push(lit),
                    ClauseState::Conflict => return false,
                }
            }
        }
        true
    }

    fn state_of(&self, clause: usize) -> ClauseState {
        let mut open = None;
        for lit in &self.solver.clauses[clause] {
            match self.values[lit.var] {
                Some(value) if value == lit.value => return ClauseState::Open,
                Some(_) => {}
                None if open.is_some_and(|other| other != *lit) => return ClauseState::Open,
                None => open = Some(*lit),
            }
        }
        open.map_or(ClauseState::Conflict, ClauseState::Unit)
    }

    fn undo_to(&mut self, before: usize) {
        for var in self.trail.drain(before..) {
            self.values[var] = None;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::cfg::CfgSet;

    fn atoms(count: usize) -> Vec<Atom> {
        (0..count)
            .map(|nth| Atom::new(&format!("a{nth}"), None))
            .collect()
    }

    /// A random predicate over these options, built from the values of `next`.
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
    fn a_solution_is_found_exactly_when_one_exists() {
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
                let lit = solver.encode(one);
                solver.add_clause(&[lit]);
            }
            let lit = solver.encode(&asked);
            let found = solver.solve(&[lit], &|_, at| bits >> (at % COUNT) & 1 == 1);

            let on = |bits: usize| -> CfgSet {
                let there = (0..COUNT).filter(|at| bits >> at & 1 == 1);
                there.map(|at| atoms[at].clone()).collect()
            };
            let is_solution =
                |on: &CfgSet| asked.holds(on) && known.iter().all(|one| one.holds(on));
            match found {
                SolveResult::Sat(values) => {
                    let bits = (0..COUNT).filter(|at| values[*at]);
                    let on = on(bits.map(|at| 1 << at).sum());
                    assert!(is_solution(&on), "{known:?} {asked:?}: {on:?}");
                    assert!(lit.holds(&values));
                    some += 1;
                }
                SolveResult::Unsat => {
                    assert!(!(0..1 << COUNT).any(|bits| is_solution(&on(bits))));
                    none += 1;
                }
                SolveResult::Unknown => panic!("six predicates are within the budget"),
            }
        }
        assert!(
            some > 300 && none > 300,
            "{some} satisfiable, {none} unsatisfiable"
        );
    }

    #[test]
    fn the_preferred_value_is_chosen_when_consistent() {
        let atoms = atoms(30);
        let mut solver = Solver::new(&atoms);
        let all: Vec<Lit> = (0..30).map(|at| Lit::new(at, true)).collect();
        // Exactly one of them is true.
        solver.add_clause(&all);
        for (nth, one) in all.iter().enumerate() {
            for other in &all[nth + 1..] {
                solver.add_clause(&[one.not(), other.not()]);
            }
        }
        for is in [true, false] {
            let SolveResult::Sat(values) = solver.solve(&[], &|_, _| is) else {
                panic!("there are thirty solutions");
            };
            assert_eq!(values.iter().filter(|is| **is).count(), 1);
        }
        assert_eq!(
            solver.solve(&[all[3], all[7]], &|_, _| true),
            SolveResult::Unsat
        );
        // A predicate that is not among the options is unconstrained.
        let other = solver.encode(&Pred::Is(Atom::new("other", None)));
        for one in [other, other.not()] {
            let found = solver.solve(&[one, all[2]], &|_, _| false);
            assert!(matches!(found, SolveResult::Sat(values) if values[2] && one.holds(&values)));
        }
    }

    #[test]
    fn a_search_over_budget_returns_unknown() {
        // The pigeonhole problem, ten items in nine places: only exhaustive search proves it
        // unsatisfiable.
        const PLACES: usize = 9;
        let atoms = atoms((PLACES + 1) * PLACES);
        let mut solver = Solver::new(&atoms);
        let at = |thing: usize, place: usize| Lit::new(thing * PLACES + place, true);
        for thing in 0..=PLACES {
            solver.add_clause(
                &(0..PLACES)
                    .map(|place| at(thing, place))
                    .collect::<Vec<_>>(),
            );
            for other in 0..thing {
                for place in 0..PLACES {
                    solver.add_clause(&[at(thing, place).not(), at(other, place).not()]);
                }
            }
        }
        assert_eq!(solver.solve(&[], &|_, _| true), SolveResult::Unknown);
    }
}
