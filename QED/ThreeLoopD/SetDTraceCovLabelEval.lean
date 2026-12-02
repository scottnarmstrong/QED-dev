/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDTraceCovPairings
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Ring

/-! # Evaluation of the Laurent labels produced by the Gram substitution -/

public section

namespace QED.ThreeLoopD.SetDTrace

open QED.Algebra.IBPCert

/-- Rational-function evaluation of a family label. -/
@[expose] noncomputable def sdTraceEvalLabel {K : Type*} [Field K]
    (D : Fin 9 → K) (l : List ℤ) : K :=
  ∏ i : Fin 9, D i ^ (-(l.getD i.val 0))

private theorem trace_eval_label_modify {K : Type*} [Field K] (D : Fin 9 → K)
    (hD : ∀ i, D i ≠ 0) (l : List ℤ) (hl : l.length = 9) (j : Fin 9) :
    sdTraceEvalLabel D (l.modify j.val (· - 1)) = sdTraceEvalLabel D l * D j := by
  classical
  unfold sdTraceEvalLabel
  have hp : (∏ i : Fin 9, if i = j then D i else 1) = D j := by simp
  rw [← hp, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hi : i.val < l.length := hl.symm ▸ i.isLt
  by_cases h : i = j
  · subst i
    have ha : (l.modify j.val (· - 1)).getD j.val 0 = l.getD j.val 0 - 1 := by
      simp [List.getD_eq_getElem?_getD, hi]
    simp only [ha, ite_true]
    rw [show -(l.getD j.val 0 - 1) = -(l.getD j.val 0) + 1 by omega, zpow_add_one₀ (hD j)]
  · have hne : i.val ≠ j.val := fun e => h (Fin.ext e)
    simp [List.getD_eq_getElem?_getD, h, Ne.symm hne]

/-- Evaluate one denominator selector in an affine Gram recipe. -/
@[expose] def sdTraceRecipeVariable {K : Type*} [Field K] (D : Fin 9 → K) :
    Option (Fin 9) → K
  | none => 1
  | some i => D i

/-- Evaluate an affine Gram recipe over a field. -/
@[expose] def sdTraceEvalRecipe {K : Type*} [Field K] (D : Fin 9 → K)
    (recipe : List (Option (Fin 9) × ℤ)) : K :=
  (recipe.map fun (k, a) => (a : K) * sdTraceRecipeVariable D k).sum

private theorem linComb_eval_map_sum {K : Type*} [CommRing K] (J : List ℤ → K) (l : LinComb) :
    LinComb.eval J 0 l = (l.map fun t => Poly.eval 0 t.2 * J t.1).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [LinComb.eval_cons, List.map_cons, List.sum_cons, ih]

private theorem linComb_eval_flatMap {ι K : Type*} [CommRing K] (J : List ℤ → K)
    (l : List ι) (f : ι → LinComb) :
    LinComb.eval J 0 (l.flatMap f) = (l.map fun a => LinComb.eval J 0 (f a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons]
    simp only [linComb_eval_map_sum, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    simp only [linComb_eval_map_sum] at ih
    rw [ih]

/-- Substituting the Gram recipes into a monomial preserves its value. -/
theorem sdTraceExpandLabel_eval {K : Type*} [Field K] (D : Fin 9 → K)
    (hD : ∀ i, D i ≠ 0) (l : List ℤ) (hl : l.length = 9) (c : ℤ)
    (es : List (ℕ × ℕ)) :
    LinComb.eval (sdTraceEvalLabel D) 0 (sdTraceExpandLabel l c es) =
      (c : K) * sdTraceEvalLabel D l *
        (es.map fun e => sdTraceEvalRecipe D (sdTraceAtomRecipe e.1 e.2)).prod := by
  induction es generalizing l c with
  | nil => simp [sdTraceExpandLabel]
  | cons e es ih =>
    obtain ⟨i,j⟩ := e
    simp only [sdTraceExpandLabel, linComb_eval_flatMap, List.map_cons, List.prod_cons]
    unfold sdTraceEvalRecipe
    rw [← mul_assoc, ← List.sum_map_mul_left, ← List.sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro t _
    obtain ⟨d,a⟩ := t
    cases d with
    | none =>
      simpa only [Function.comp_apply, sdTraceRecipeVariable, mul_one, Int.cast_mul,
        mul_assoc, mul_left_comm, mul_comm, sdTraceEvalRecipe] using ih l hl (c * a)
    | some k =>
      have hlen : (l.modify k.val (· - 1)).length = 9 := by simpa using hl
      rw [ih _ hlen, trace_eval_label_modify D hD l hl k]
      simp only [sdTraceRecipeVariable, Int.cast_mul, sdTraceEvalRecipe]
      ring

/-- The base label has one integer for each of the nine family denominators. -/
theorem sdTraceInsertionLabel_length (σ : Fin 6) (j : Fin 4) :
    (sdTraceInsertionLabel σ j).length = 9 := by
  simp [sdTraceInsertionLabel]

/-- Collecting the expanded labels preserves the evaluation of all substituted Gram terms. -/
theorem sdTraceLabelBlock_eval_recipes {K : Type*} [Field K] (D : Fin 9 → K)
    (hD : ∀ i, D i ≠ 0) (σ : Fin 6) (j : Fin 4) (l : LinComb) :
    LinComb.eval (sdTraceEvalLabel D) 0 (sdTraceLabelBlock σ j l) =
      (l.map fun t =>
        ((t.2.getD 0 0 * (2 : ℤ) ^ (4 - t.1.length) : ℤ) : K) *
          sdTraceEvalLabel D (sdTraceInsertionLabel σ j) *
          ((sdTraceDecodeEdges t.1).map fun e =>
            sdTraceEvalRecipe D (sdTraceAtomRecipe e.1 e.2)).prod).sum := by
  unfold sdTraceLabelBlock
  rw [LinComb.eval_sumTree, List.map_map]
  simp only [Function.comp_def, LinComb.eval_cons, LinComb.eval_nil, add_zero]
  rw [← linComb_eval_map_sum, linComb_eval_flatMap]
  congr 1
  apply List.map_congr_left
  intro t _
  exact sdTraceExpandLabel_eval D hD _ (sdTraceInsertionLabel_length σ j) _ _

end QED.ThreeLoopD.SetDTrace

end
