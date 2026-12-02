/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDTraceCovEncoding
public import QED.ThreeLoopD.SetDTraceCovWordEval
import Mathlib.Algebra.BigOperators.Ring.List

/-! # Evaluation of the compact signed word sums -/

public section

namespace QED.ThreeLoopD.SetDTrace

open QED.Algebra.DiracTrace QED.Algebra.IBPCert

/-- Evaluation of the closed pairing list gives its trace whenever all the
input word's encoded endpoints are in the eleven-atom alphabet. -/
theorem sdTraceClosedPairings_eval (v : ℕ → Fin 4 → ℂ) (σ : Fin 6) (j : Fin 4)
    (h : ∀ t ∈ traceFactorPairings (sdTraceClosedFactors σ j),
      ∀ e ∈ t.2, e.1 < 11 ∧ e.2 < 11) :
    LinComb.eval (sdTraceEvalEdgeLabel v) 0 (sdTraceClosedPairings σ j) =
      sdTraceFactorTrace v (sdTraceClosedFactors σ j) := by
  rw [sdTraceClosedPairings, sdTraceSumTreeEval _ _ _ h, sdTraceFactorTrace]
  exact (traceFactorProduct_eq_pairings v _).symm

private theorem eval_neg_pairings (v : ℕ → Fin 4 → ℂ) (l : List (TracePairing ℕ)) :
    ((l.map fun t => (-t.1, t.2)).map (evalTracePairing (traceGram v))).sum =
      -(l.map (evalTracePairing (traceGram v))).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, evalTracePairing, Int.cast_neg, neg_mul]
    rw [neg_add, add_comm]

/-- Evaluation of the open pairing list gives the difference of the two words. -/
theorem sdTraceOpenPairings_eval (v : ℕ → Fin 4 → ℂ)
    (h₁ : ∀ t ∈ traceFactorPairings (sdTraceOpenFactors false),
      ∀ e ∈ t.2, e.1 < 11 ∧ e.2 < 11)
    (h₂ : ∀ t ∈ traceFactorPairings (sdTraceOpenFactors true),
      ∀ e ∈ t.2, e.1 < 11 ∧ e.2 < 11) :
    LinComb.eval (sdTraceEvalEdgeLabel v) 0 sdTraceOpenPairings =
      sdTraceFactorTrace v (sdTraceOpenFactors false) -
        sdTraceFactorTrace v (sdTraceOpenFactors true) := by
  let l := traceFactorPairings (sdTraceOpenFactors false)
  let r := traceFactorPairings (sdTraceOpenFactors true)
  let neg := fun t : TracePairing ℕ => (-t.1, t.2)
  have he : sdTraceOpenPairings =
      LinComb.sumTree 14 ((l ++ r.map neg).map fun t => [sdTraceEncodeTerm t]) := by
    simp only [sdTraceOpenPairings, List.map_append, List.map_map, Function.comp_def, l, r, neg]
  have hb : ∀ t ∈ l ++ r.map neg, ∀ e ∈ t.2, e.1 < 11 ∧ e.2 < 11 := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact h₁ t ht
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
      exact h₂ x hx
  rw [he, sdTraceSumTreeEval _ _ _ hb, List.map_append, List.sum_append,
    eval_neg_pairings v r]
  change ((l.map (evalTracePairing (traceGram v))).sum) -
      (r.map (evalTracePairing (traceGram v))).sum = _
  have hL : (l.map (evalTracePairing (traceGram v))).sum =
      sdTraceFactorTrace v (sdTraceOpenFactors false) :=
    (traceFactorProduct_eq_pairings v _).symm
  have hR : (r.map (evalTracePairing (traceGram v))).sum =
      sdTraceFactorTrace v (sdTraceOpenFactors true) :=
    (traceFactorProduct_eq_pairings v _).symm
  rw [hL, hR]

end QED.ThreeLoopD.SetDTrace

end
