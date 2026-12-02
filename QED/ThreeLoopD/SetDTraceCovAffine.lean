/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDTraceCovLabelEval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! # Affine reconstruction of the family Gram recipes -/

public section

namespace QED.ThreeLoopD.SetDTrace

/-- Coordinate selector for reading off an affine coefficient. -/
@[expose] def sdTraceSelector (k j : Fin 9) : ℤ := if j = k then 1 else 0

/-- Sampling the twice-Gram table at zero and the coordinate selectors gives
its affine coefficients exactly. -/
theorem sdTraceGramTwice_affine (D : Fin 9 → ℂ) (i j : Fin 4) :
    sdTraceGramTwice D i j =
      ((sdTraceGramTwice (fun _ => (0 : ℤ)) i j : ℤ) : ℂ) +
        ∑ k : Fin 9, ((sdTraceGramTwice (sdTraceSelector k) i j -
          sdTraceGramTwice (fun _ => (0 : ℤ)) i j : ℤ) : ℂ) * D k := by
  fin_cases i <;> fin_cases j <;>
    simp [sdTraceGramTwice, sdTraceSelector, Fin.sum_univ_succ] <;> ring

private theorem eval_recipe_filter_zero (D : Fin 9 → ℂ) (l : List (Option (Fin 9) × ℤ)) :
    sdTraceEvalRecipe D (l.filter (fun t => t.2 != 0)) = sdTraceEvalRecipe D l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨sel, c⟩
    by_cases h : c = 0 <;> simp [h, sdTraceEvalRecipe] at ih ⊢
    all_goals exact ih

private theorem cast_atom_gram (D : Fin 9 → ℤ) (i j : Nat) :
    (sdTraceAtomGramTwice D i j : ℂ) =
      ∑ a : Fin 4, ∑ b : Fin 4,
        (sdTraceMomentumCoeffs (Fin.ofNat 6 i) a : ℂ) *
        (sdTraceMomentumCoeffs (Fin.ofNat 6 j) b : ℂ) * ((sdTraceGramTwice D a b : ℤ) : ℂ) := by
  simp only [sdTraceAtomGramTwice, List.sum_ofFn, Int.cast_sum, Int.cast_mul]

/-- The recipe computed from integer samples gives the affine combination of
the family Gram entries for the two momentum atoms. -/
theorem sdTraceAtomRecipe_eval (D : Fin 9 → ℂ) (i j : Nat) :
    sdTraceEvalRecipe D (sdTraceAtomRecipe i j) =
      ∑ a : Fin 4, ∑ b : Fin 4,
        (sdTraceMomentumCoeffs (Fin.ofNat 6 i) a : ℂ) *
        (sdTraceMomentumCoeffs (Fin.ofNat 6 j) b : ℂ) * sdTraceGramTwice D a b := by
  unfold sdTraceAtomRecipe
  rw [eval_recipe_filter_zero]
  simp only [sdTraceEvalRecipe, List.map_cons, List.sum_cons, List.map_ofFn, List.sum_ofFn,
    sdTraceRecipeVariable, mul_one, Function.comp_apply, Int.cast_sub, cast_atom_gram]
  let w := fun a b => (sdTraceMomentumCoeffs (Fin.ofNat 6 i) a : ℂ) *
    (sdTraceMomentumCoeffs (Fin.ofNat 6 j) b : ℂ)
  let c := fun a b => ((sdTraceGramTwice (fun _ => (0 : ℤ)) a b : ℤ) : ℂ)
  let q := fun k a b => ((sdTraceGramTwice (fun x => if x = k then 1 else 0) a b : ℤ) : ℂ)
  change (∑ a, ∑ b, w a b * c a b) +
      (∑ k, ((∑ a, ∑ b, w a b * q k a b) - (∑ a, ∑ b, w a b * c a b)) * D k) =
    ∑ a, ∑ b, w a b * sdTraceGramTwice D a b
  simp_rw [sdTraceGramTwice_affine D, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  simp only [Int.cast_sub]
  change _ = (∑ a, ∑ b, w a b * c a b) +
    ∑ a, ∑ b, ∑ k, w a b * ((q k a b - c a b) * D k)
  congr 1
  simp only [← Finset.sum_sub_distrib, Finset.sum_mul, ← mul_sub]
  rw [Finset.sum_comm (f := fun (k : Fin 9) (a : Fin 4) =>
    ∑ b, w a b * (q k a b - c a b) * D k)]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm (f := fun (k : Fin 9) (b : Fin 4) =>
    w a b * (q k a b - c a b) * D k)]
  simp only [mul_assoc]

end QED.ThreeLoopD.SetDTrace

end
