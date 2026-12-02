/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDTraceCovPairings
import Mathlib.Tactic.Ring

/-! # Evaluation of the encoded Gram pairings used by the set (d) trace checker -/

public section

namespace QED.ThreeLoopD.SetDTrace

open QED.Algebra.DiracTrace QED.Algebra.IBPCert

private theorem trace_gram_symmetric (v : ℕ → Fin 4 → ℂ) (i j : ℕ) :
    traceGram v i j = traceGram v j i := by
  unfold traceGram dotV
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro ν _
  have h : Minkowski.metric μ ν = Minkowski.metric ν μ := by
    rcases eq_or_ne μ ν with rfl | h
    · rfl
    · simp [Minkowski.metric, h, Ne.symm h]
  rw [h]
  ring

/-- Interpret the edge label of one sparse trace term as a product of Gram entries. -/
@[expose] noncomputable def sdTraceEvalEdgeLabel (v : ℕ → Fin 4 → ℂ) (l : List ℤ) : ℂ :=
  evalTraceEdges (traceGram v) (sdTraceDecodeEdges l)

private theorem encode_edge_eval (v : ℕ → Fin 4 → ℂ) (a b : ℕ) (ha : a < 11) (hb : b < 11) :
    (let n : ℕ := 11 * min a b + max a b
     traceGram v (n / 11) (n % 11)) = traceGram v a b := by
  have hd : (11 * min a b + max a b) / 11 = min a b := by omega
  have hm : (11 * min a b + max a b) % 11 = max a b := by omega
  dsimp only
  rw [hd, hm]
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, trace_gram_symmetric]

private theorem insert_edge_perm (a : ℤ) (l : List ℤ) :
    (sdTraceInsertEdge a l).Perm (a :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons b l ih =>
    cases h : intCmp a b with
    | lt => simp [sdTraceInsertEdge, h]
    | eq => simp [sdTraceInsertEdge, h]
    | gt =>
      simp only [sdTraceInsertEdge, h]
      exact (ih.cons b).trans (List.Perm.swap _ _ _)

private theorem sort_edges_perm (l : List ℤ) : (sdTraceSortEdges l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a l ih => exact (insert_edge_perm a _).trans (ih.cons a)

/-- Sorting and encoding a bounded pairing preserves its Gram monomial. -/
theorem sdTraceEncodeTerm_eval (v : ℕ → Fin 4 → ℂ) (t : TracePairing ℕ)
    (h : ∀ e ∈ t.2, e.1 < 11 ∧ e.2 < 11) :
    LinComb.eval (sdTraceEvalEdgeLabel v) 0 [sdTraceEncodeTerm t] =
      evalTracePairing (traceGram v) t := by
  rcases t with ⟨c, es⟩
  simp only [LinComb.eval_cons, LinComb.eval_nil, add_zero, sdTraceEncodeTerm,
    Poly.eval_cons, Poly.eval_nil, mul_zero, evalTracePairing]
  congr 1
  unfold sdTraceEvalEdgeLabel sdTraceDecodeEdges evalTraceEdges
  simp only [List.map_map]
  rw [(sort_edges_perm _).map
    ((fun e : ℕ × ℕ => traceGram v e.1 e.2) ∘
      fun i : ℤ => (i.toNat / 11, i.toNat % 11)) |>.prod_eq]
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro e he
  exact encode_edge_eval v e.1 e.2 (h e he).1 (h e he).2

/-- The sparse collector preserves the sum of the encoded Gram monomials. -/
theorem sdTraceSumTreeEval (v : ℕ → Fin 4 → ℂ) (fuel : ℕ) (ts : List (TracePairing ℕ))
    (h : ∀ t ∈ ts, ∀ e ∈ t.2, e.1 < 11 ∧ e.2 < 11) :
    LinComb.eval (sdTraceEvalEdgeLabel v) 0
      (LinComb.sumTree fuel (ts.map fun t => [sdTraceEncodeTerm t])) =
      (ts.map (evalTracePairing (traceGram v))).sum := by
  rw [LinComb.eval_sumTree, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  exact sdTraceEncodeTerm_eval v t (h t ht)

private theorem poly_at_zero (p : Poly) : Poly.eval (0 : ℂ) p = (p.getD 0 0 : ℂ) := by
  cases p <;> simp [Poly.eval]

/-- One successful computation of a contracted product preserves its
weighted nested contraction. -/
theorem sdTraceContractedPair_eval (v : ℕ → Fin 4 → ℂ) (a b : List ℤ × Poly)
    (c : ℤ) (es : List (ℕ × ℕ))
    (h : eliminateTraceIndices [10, 9, 8, 7, 6] (sdTraceDecodeEdges (a.1 ++ b.1)) =
      some (c, es))
    (hb : ∀ e ∈ es, e.1 < 11 ∧ e.2 < 11) :
    LinComb.eval (sdTraceEvalEdgeLabel v) 0
      [sdTraceEncodeTerm (a.2.getD 0 0 * b.2.getD 0 0 * c, es)] =
    Poly.eval 0 a.2 * Poly.eval 0 b.2 *
      evalTraceContractions v [6, 7, 8, 9, 10] (sdTraceDecodeEdges (a.1 ++ b.1)) := by
  have he := eliminateTraceIndices_sound [10, 9, 8, 7, 6] _ v h
  rw [sdTraceEncodeTerm_eval v _ hb, poly_at_zero, poly_at_zero]
  change evalTraceContractions v [6, 7, 8, 9, 10] _ = _ at he
  rw [he]
  simp only [evalTracePairing, Int.cast_mul, mul_assoc]

end QED.ThreeLoopD.SetDTrace

end
