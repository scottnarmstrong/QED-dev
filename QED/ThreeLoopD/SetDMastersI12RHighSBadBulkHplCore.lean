/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkHplAtoms
import Mathlib.Tactic.IntervalCases

/-!
# Set (d), master I₁₂: rational HPL coefficients of the bulk core

The Taylor convolutions and polynomial factors are evaluated using
the rational HPL shuffle product.
-/

public section

open Set Real QED.Polylog QED.Polylog.HPL

namespace QED.ThreeLoopD

/-- Rational HPL terms of an exponential coefficient. -/
@[expose] def i12HSBadBulkExpTerms (s : List I12HSBadHplTerm) (n : ℕ) :
    List I12HSBadHplTerm :=
  i12HSBadHplScale (n.factorial : ℚ)⁻¹ (i12HSBadHplPower s n)

private theorem i12HSBadBulkExpTerms_eval (s : List I12HSBadHplTerm) (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadBulkExpTerms s n) x =
      i12HSBadHplEval s x ^ n / n.factorial := by
  rw [i12HSBadBulkExpTerms, i12HSBadHplEval_scale, i12HSBadHplEval_power _ _ hx]
  simp [div_eq_mul_inv, mul_comm]

/-- Balanced gamma coefficients through cubic order. -/
@[expose] def i12HSBadBulkGammaTerms : ℕ → List I12HSBadHplTerm
  | 0 => [i12HSBadHplRational 1]
  | 2 => [⟨-2 / 3, 0, 1, 0, 0, 0, 0, []⟩]
  | 3 => [⟨16, 0, 0, 1, 0, 0, 0, []⟩]
  | _ => []

private theorem i12HSBadBulkGammaTerms_eval {n : ℕ} (hn : n < 4) (x : ℝ) :
    i12HSBadHplEval (i12HSBadBulkGammaTerms n) x = i12HSBadBulkGammaCoeff n := by
  interval_cases n <;> norm_num [i12HSBadBulkGammaTerms, i12HSBadBulkGammaCoeff,
    i12HSBadHplEval, i12HSBadHplRational, I12HSBadHplTerm.eval, I12HSBadHplTerm.constant]
  ring

/-- Terms for the product of an exponential and a rescaled gamma ratio. -/
@[expose] def i12HSBadBulkGammaExpTerms (s : List I12HSBadHplTerm) (c : ℚ) (n : ℕ) :
    List I12HSBadHplTerm :=
  i12HSBadHplSumTerms (n + 1) fun i =>
    i12HSBadHplProduct (i12HSBadBulkExpTerms s i)
      (i12HSBadHplScale (c ^ (n - i)) (i12HSBadBulkGammaTerms (n - i)))

theorem i12HSBadBulkGammaExpTerms_eval (s : List I12HSBadHplTerm) (c : ℚ)
    {n : ℕ} (hn : n < 4) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadBulkGammaExpTerms s c n) x =
      i12HSBadBulkGammaExpCoeff (i12HSBadHplEval s x) (c : ℝ) n := by
  rw [i12HSBadBulkGammaExpTerms, i12HSBadHplEval_sumTerms, i12HSBadBulkGammaExpCoeff]
  apply Finset.sum_congr rfl
  intro i _
  rw [i12HSBadHplEval_product _ _ hx, i12HSBadBulkExpTerms_eval _ _ hx,
    i12HSBadHplEval_scale, i12HSBadBulkGammaTerms_eval (by omega : n - i < 4), Rat.cast_pow]

/-- The coefficient of the central numerator in the HPL basis. -/
@[expose] def i12HSBadBulkNTerms (n : ℕ) : List I12HSBadHplTerm :=
  let f := fun j => i12HSBadBulkWordTerms (i12HSBadBulkWordsQ j).1
  let s := fun j => i12HSBadBulkWordTerms (i12HSBadBulkWordsQ j).2
  let E := i12HSBadBulkExpTerms i12HSBadBulkUnitSlopeTerms
  let d := fun j => f j ++ i12HSBadHplScale (-1) (E j)
  let p := fun i ts => i12HSBadHplProduct (i12HSBadBulkPTerms i) ts
  match n with
  | 0 => p 0 (d 0)
  | j + 1 => p 0 (d (j + 1)) ++ p 1 (d j) ++ p 2 (s j) ++ p 3 (f j) ++
      p 4 (E j) ++ if j = 0 then [] else p 5 (E (j - 1))

theorem i12HSBadBulkNTerms_eval (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadBulkNTerms n) x = i12HSBadBulkNCoeff x n := by
  cases n with
  | zero =>
    simp [i12HSBadBulkNTerms, i12HSBadBulkNCoeff, i12HSBadHplEval_product _ _ hx,
      i12HSBadHplEval_append, i12HSBadHplEval_scale, i12HSBadBulkExpTerms_eval _ _ hx,
      i12HSBadBulkUnitSlopeTerms_eval hx, i12HSBadBulkECoeff, i12HSBadBulkFWords_eval,
      i12HSBadBulkPTerms_eval, sub_eq_add_neg]
  | succ j =>
    by_cases hj : j = 0 <;>
      simp [i12HSBadBulkNTerms, i12HSBadBulkNCoeff, i12HSBadHplEval_product _ _ hx,
        i12HSBadHplEval_append, i12HSBadHplEval_scale, i12HSBadBulkExpTerms_eval _ _ hx,
        i12HSBadBulkUnitSlopeTerms_eval hx, i12HSBadBulkECoeff, i12HSBadBulkFWords_eval,
        i12HSBadBulkSWords_eval, i12HSBadBulkPTerms_eval, sub_eq_add_neg, add_assoc, hj]

/-- Rational HPL coefficients of the core after removing its initial zero. -/
@[expose] def i12HSBadBulkCoreTerms (n : ℕ) : List I12HSBadHplTerm :=
  if n = 0 then [] else
    i12HSBadHplScale (1 / 4) (i12HSBadHplSumTerms (n + 1) fun i =>
      i12HSBadHplProduct (i12HSBadBulkGammaExpTerms i12HSBadBulkPlusSlopeTerms 1 i)
        (i12HSBadBulkNTerms (n + 1 - i))) ++
    i12HSBadHplProduct [⟨-1, 0, 0, 0, 4, 0, 0, []⟩]
      (i12HSBadBulkGammaExpTerms i12HSBadBulkMinusSlopeTerms (-1 / 2) n)

theorem i12HSBadBulkCoreTerms_eval {n : ℕ} (hn : n < 4) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval (i12HSBadBulkCoreTerms n) x = i12HSBadBulkCoreCoeff x n := by
  by_cases h0 : n = 0
  · subst n
    simp [i12HSBadBulkCoreTerms, i12HSBadHplEval, i12HSBadBulkCoreCoeff_zero hx]
  have hS :
      (∑ i ∈ Finset.range (n + 1),
        i12HSBadHplEval (i12HSBadHplProduct
          (i12HSBadBulkGammaExpTerms i12HSBadBulkPlusSlopeTerms 1 i)
          (i12HSBadBulkNTerms (n + 1 - i))) x) =
        ∑ i ∈ Finset.range (n + 1), i12HSBadBulkGammaExpCoeff (i12HSBadBulkPlusSlope x) 1 i *
          i12HSBadBulkNCoeff x (n + 1 - i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [i12HSBadHplEval_product _ _ hx, i12HSBadBulkGammaExpTerms_eval _ _ (by omega) hx,
      i12HSBadBulkPlusSlopeTerms_eval hx, Rat.cast_one, i12HSBadBulkNTerms_eval _ hx]
  rw [i12HSBadBulkCoreTerms, ite_eq_right h0, i12HSBadHplEval_append, i12HSBadHplEval_scale,
    i12HSBadHplEval_sumTerms, hS, i12HSBadHplEval_product _ _ hx, i12HSBadHplEval_single,
    i12HSBadBulkGammaExpTerms_eval _ _ hn hx, i12HSBadBulkMinusSlopeTerms_eval hx]
  simp [i12HSBadBulkCoreCoeff, I12HSBadHplTerm.eval, I12HSBadHplTerm.constant]
  ring

end QED.ThreeLoopD
