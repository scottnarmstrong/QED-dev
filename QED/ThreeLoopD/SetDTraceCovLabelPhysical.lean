/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDTraceCovAffine
public import QED.ThreeLoopD.SetDTraceCovBasisSum
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Evaluation of the family labels on the momentum Gram matrix -/

public section

namespace QED.ThreeLoopD.SetDTrace

open QED.Algebra.DiracTrace QED.Algebra.IBPCert

private theorem dot_add_left (x y z : Fin 4 → ℂ) : dotV (x + y) z = dotV x z + dotV y z := by
  simp [dotV, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

private theorem dot_sub_left (x y z : Fin 4 → ℂ) : dotV (x - y) z = dotV x z - dotV y z := by
  simp [dotV, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

private theorem dot_add_right (x y z : Fin 4 → ℂ) : dotV x (y + z) = dotV x y + dotV x z := by
  simp [dotV, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem dot_sub_right (x y z : Fin 4 → ℂ) : dotV x (y - z) = dotV x y - dotV x z := by
  simp [dotV, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- At physical denominators, the cached recipe is twice the Gram entry
of the corresponding two momentum letters. -/
theorem sdTraceAtomRecipe_physical (k₁ k₂ L : Fin 4 → ℂ) (i j : Fin 6) :
    sdTraceEvalRecipe (sdTraceDen k₁ k₂ L) (sdTraceAtomRecipe i.val j.val) =
      2 * traceGram (sdTraceMomentumValues k₁ k₂ L) i.val j.val := by
  rw [sdTraceAtomRecipe_eval]
  simp only [Fin.ofNat_val_eq_self, sdTraceGramTwice_eq_dotV]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, sdTraceMomentumCoeffs, traceGram, sdTraceMomentumValues,
      sdTraceVectors, dot_add_left, dot_sub_left, dot_add_right, dot_sub_right] <;>
    ring

private theorem product_recipe_physical (k₁ k₂ L : Fin 4 → ℂ) (es : List (ℕ × ℕ))
    (h : ∀ e ∈ es, e.1 < 6 ∧ e.2 < 6) :
    (es.map fun e => sdTraceEvalRecipe (sdTraceDen k₁ k₂ L)
      (sdTraceAtomRecipe e.1 e.2)).prod =
      (2 : ℂ) ^ es.length * evalTraceEdges (traceGram (sdTraceMomentumValues k₁ k₂ L)) es := by
  induction es with
  | nil => simp [evalTraceEdges]
  | cons e es ih =>
    obtain ⟨i,j⟩ := e
    have hij := h (i,j) (List.mem_cons_self ..)
    simp only [List.map_cons, List.prod_cons, List.length_cons, evalTraceEdges]
    rw [sdTraceAtomRecipe_physical k₁ k₂ L ⟨i,hij.1⟩ ⟨j,hij.2⟩,
      ih (fun f hf => h f (List.mem_cons_of_mem _ hf)), pow_succ]
    unfold evalTraceEdges
    ring

private theorem eval_poly_const (p : Poly) : Poly.eval (0 : ℂ) p = (p.getD 0 0 : ℂ) := by
  cases p <;> simp [Poly.eval]

private theorem eval_gram_list (v : ℕ → Fin 4 → ℂ) (l : LinComb) :
    LinComb.eval (sdTraceEvalEdgeLabel v) 0 l =
      (l.map fun t => Poly.eval 0 t.2 * sdTraceEvalEdgeLabel v t.1).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, LinComb.eval_cons, ih]

/-- The factor 16 in the compiled labels clears the powers of two from the
doubled Gram map, leaving the value of the original Gram contraction. -/
theorem sdTraceLabelBlock_physical (σ : Fin 6) (j : Fin 4) (k₁ k₂ L : Fin 4 → ℂ)
    (hD : ∀ i, sdTraceDen k₁ k₂ L i ≠ 0) (l : LinComb)
    (h : ∀ t ∈ l, t.1.length ≤ 4 ∧
      ∀ e ∈ sdTraceDecodeEdges t.1, e.1 < 6 ∧ e.2 < 6) :
    LinComb.eval (sdTraceEvalLabel (sdTraceDen k₁ k₂ L)) 0 (sdTraceLabelBlock σ j l) =
      16 * sdTraceEvalLabel (sdTraceDen k₁ k₂ L) (sdTraceInsertionLabel σ j) *
        LinComb.eval (sdTraceEvalEdgeLabel (sdTraceMomentumValues k₁ k₂ L)) 0 l := by
  rw [sdTraceLabelBlock_eval_recipes _ hD, eval_gram_list, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro t ht
  have hw := (h t ht).1
  rw [product_recipe_physical k₁ k₂ L _ (h t ht).2, eval_poly_const, sdTraceEvalEdgeLabel]
  rw [show (sdTraceDecodeEdges t.1).length = t.1.length by simp [sdTraceDecodeEdges]]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  generalize he : t.1.length = n at *
  have hp : (2 : ℂ) ^ (4 - n) * 2 ^ n = 16 := by
    rw [← pow_add, Nat.sub_add_cancel hw]
    norm_num
  linear_combination
    (t.2.getD 0 0 : ℂ) *
      sdTraceEvalLabel (sdTraceDen k₁ k₂ L) (sdTraceInsertionLabel σ j) *
      evalTraceEdges (traceGram (sdTraceMomentumValues k₁ k₂ L)) (sdTraceDecodeEdges t.1) * hp

end QED.ThreeLoopD.SetDTrace

end
