/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.DiracTraceWord
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Ring

/-!
# Signed pairings of slash words

Pairings separate the combinatorics of the trace from the evaluation of
the Gram entries. Each summand is an integer times a product of Gram
entries, so index contraction can operate directly on its list of edges.
-/

public section

namespace QED.Algebra.DiracTrace

/-- An integer coefficient and a list of Gram factors indexed by their endpoints. -/
abbrev TracePairing (ι : Type*) := ℤ × List (ι × ι)

/-- The product part of a trace pairing. -/
@[expose] def evalTraceEdges {ι R : Type*} [CommRing R] (G : ι → ι → R)
    (edges : List (ι × ι)) : R :=
  (edges.map fun e => G e.1 e.2).prod

/-- Evaluate a signed list of Gram factors. -/
@[expose] def evalTracePairing {ι R : Type*} [CommRing R] (G : ι → ι → R)
    (term : TracePairing ι) : R :=
  term.1 * evalTraceEdges G term.2

/-- Expand a slash word into signed pairings. Empty words evaluate to four. -/
@[expose] def tracePairings {ι : Type*} : List ι → List (TracePairing ι)
  | [] => [(4, [])]
  | i :: w =>
    (List.ofFn fun k : Fin w.length =>
      (tracePairings (w.eraseIdx k)).map fun t =>
        (-((-1 : ℤ) ^ k.val) * t.1, (i, w.get k) :: t.2)).flatten
termination_by w => w.length
decreasing_by
  have h := List.length_eraseIdx_of_lt k.isLt (l := w)
  simp only [List.length_cons]
  omega

private theorem evalTracePairing_insert {ι R : Type*} [CommRing R] (G : ι → ι → R)
    (i j : ι) (c : ℤ) (l : List (TracePairing ι)) :
    ((l.map fun t => (c * t.1, (i, j) :: t.2)).map (evalTracePairing G)).sum =
      (c : R) * G i j * (l.map (evalTracePairing G)).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
    simp only [evalTracePairing, evalTraceEdges, List.map_cons, List.prod_cons, Int.cast_mul]
    ring

/-- The signed pairing expansion computes the same value as recursive trace evaluation. -/
theorem evalTracePairings_eq_trWord {n : ℕ} {R : Type*} [CommRing R] (G : Fin n → Fin n → R)
    (w : List (Fin n)) :
    ((tracePairings w).map (evalTracePairing G)).sum = trWord G w := by
  induction w using tracePairings.induct with
  | case1 => simp [tracePairings, evalTracePairing, evalTraceEdges, trWord]
  | case2 i w ih =>
    rw [tracePairings, trWord, List.map_flatten, List.sum_flatten, List.map_map,
      List.map_ofFn, List.sum_ofFn, List.sum_ofFn, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Function.comp_apply]
    rw [evalTracePairing_insert, ih]
    push_cast
    ring

end QED.Algebra.DiracTrace

end
