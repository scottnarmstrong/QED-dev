/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2ScaleAlgebra
import QED.ThreeLoopE.SetEMastersI4P2ScaleLi2Value

/-!
# Set (e), master I₄: integrating scale polynomials at the scale pole

When one factor consists entirely of normalized affine logarithms,
it vanishes at zero and the product remains integrable under division
by the scale. The moment values are linear in each list of coefficients.
-/

@[expose] public section

open MeasureTheory Set Real
open QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

/-- A linear combination of normalized affine logarithms. -/
noncomputable def i4ScaleAffineLin (u : List (ℝ × ℝ)) (s : ℝ) : ℝ :=
  (u.map fun t => t.1 * log (1 - t.2 * s)).sum

/-- The scale-pole integral of one logarithm factor and one normalized affine log. -/
noncomputable def i4ScaleLogPairZero : I4ScaleLogLetter → ℝ → ℝ
  | .one, b => -dilogI b
  | .scale, b => i4Trilog b
  | .affine a, b => i4ScaleLogProductZeroValue a b

private theorem i4_scale_log_pair_zero {u : I4ScaleLogLetter} {b : ℝ}
    (hu : i4ScaleLogLetterValid u) (hb : b < 1) :
    let f (s : ℝ) := i4ScaleLogLetterFun u s * log (1 - b * s) / s
    IntegrableOn f (Ioo 0 1) ∧ (∫ s in Ioo (0 : ℝ) 1, f s) = i4ScaleLogPairZero u b := by
  cases u with
  | one =>
    simpa only [i4ScaleLogLetterFun, i4ScaleLogPairZero, one_mul] using
      i4_scale_log_div_value hb
  | scale =>
    have h := i4_scale_test_product hb (e := 0) (q := 0) (Or.inl rfl) (Or.inl rfl)
    simpa only [i4ScaleLogLetterFun, i4ScaleTestLog, i4ScaleTestProductValue, i4ScaleLogPairZero,
      ite_true, sub_zero] using h
  | affine a =>
    have ha : a < 1 := hu
    by_cases h : a = 0
    · subst a
      have hh := i4_scale_log_product_zero_value (a := 0) (b := b) zero_lt_one hb
      simp only [zero_mul, sub_zero, log_one, zero_div] at hh
      simp [i4ScaleLogLetterFun, i4ScaleLogPairZero, ← hh]
    · have hq : 1 / a < 0 ∨ 1 < 1 / a := i4_scale_affine_pole_location ha h
      have hh := i4_scale_test_product hb (e := 1 / a) (q := 0) (Or.inr hq) (Or.inl rfl)
      simpa only [i4ScaleLogLetterFun, i4ScaleTestLog, i4ScaleTestProductValue,
        i4ScaleLogPairZero, ite_eq_right (inv_ne_zero h), ite_true, one_div, inv_inv,
        sub_zero] using hh

/-- The evaluated scale-pole integral of two linear combinations. -/
noncomputable def i4ScaleLinProdZeroValue (u : List (ℝ × I4ScaleLogLetter))
    (v : List (ℝ × ℝ)) : ℝ :=
  (u.map fun t => (v.map fun w => (t.1 * w.1) * i4ScaleLogPairZero t.2 w.2).sum).sum

private theorem i4_scale_lin_prod_zero_aux (t : ℝ × I4ScaleLogLetter) (v : List (ℝ × ℝ))
    (ht : i4ScaleLogLetterValid t.2) (hv : ∀ w ∈ v, w.2 < 1) :
    let f (s : ℝ) := t.1 * i4ScaleLogLetterFun t.2 s * i4ScaleAffineLin v s / s
    IntegrableOn f (Ioo 0 1) ∧ (∫ s in Ioo (0 : ℝ) 1, f s) = i4ScaleLinProdZeroValue [t] v := by
  induction v with
  | nil => simp [i4ScaleAffineLin, i4ScaleLinProdZeroValue]
  | cons w v ih =>
    dsimp only
    obtain ⟨hi, hI⟩ := ih (fun x hx => hv x (List.mem_cons_of_mem _ hx))
    obtain ⟨hg, hG⟩ := i4_scale_log_pair_zero ht (hv w (by simp))
    let g (s : ℝ) := i4ScaleLogLetterFun t.2 s * log (1 - w.2 * s) / s
    let f (s : ℝ) := t.1 * i4ScaleLogLetterFun t.2 s * i4ScaleAffineLin v s / s
    have e : (fun s => t.1 * i4ScaleLogLetterFun t.2 s * i4ScaleAffineLin (w :: v) s / s) =
        fun s => (t.1 * w.1) * g s + f s := by
      funext s
      simp only [i4ScaleAffineLin, List.map_cons, List.sum_cons, g, f]
      ring
    rw [e]
    refine ⟨(hg.const_mul _).add hi, ?_⟩
    rw [integral_add (hg.const_mul _) hi, integral_const_mul]
    change (t.1 * w.1) * (∫ s in Ioo (0 : ℝ) 1, g s) + (∫ s in Ioo (0 : ℝ) 1, f s) = _
    rw [show (∫ s in Ioo (0 : ℝ) 1, g s) = i4ScaleLogPairZero t.2 w.2 from hG,
      show (∫ s in Ioo (0 : ℝ) 1, f s) = i4ScaleLinProdZeroValue [t] v from hI]
    simp [i4ScaleLinProdZeroValue]

/-- Integrability and evaluation with a vanishing affine-log factor. -/
theorem i4_scale_lin_prod_zero_value
    (u : List (ℝ × I4ScaleLogLetter)) (v : List (ℝ × ℝ))
    (hu : ∀ t ∈ u, i4ScaleLogLetterValid t.2) (hv : ∀ t ∈ v, t.2 < 1) :
    let f (s : ℝ) := i4ScaleLin u s * i4ScaleAffineLin v s / s
    IntegrableOn f (Ioo 0 1) ∧ (∫ s in Ioo (0 : ℝ) 1, f s) = i4ScaleLinProdZeroValue u v := by
  induction u with
  | nil => simp [i4ScaleLin, i4ScaleLinProdZeroValue]
  | cons t u ih =>
    dsimp only
    obtain ⟨hi, hI⟩ := ih (fun x hx => hu x (List.mem_cons_of_mem _ hx))
    obtain ⟨hj, hJ⟩ := i4_scale_lin_prod_zero_aux t v (hu t (by simp)) hv
    let f (s : ℝ) := i4ScaleLin u s * i4ScaleAffineLin v s / s
    let g (s : ℝ) := t.1 * i4ScaleLogLetterFun t.2 s * i4ScaleAffineLin v s / s
    have e : (fun s => i4ScaleLin (t :: u) s * i4ScaleAffineLin v s / s) =
        fun s => g s + f s := by
      funext s
      simp only [i4ScaleLin, List.map_cons, List.sum_cons, g, f]
      ring
    rw [e]
    refine ⟨hj.add hi, ?_⟩
    rw [integral_add hj hi]
    change (∫ s in Ioo (0 : ℝ) 1, g s) + (∫ s in Ioo (0 : ℝ) 1, f s) = _
    rw [show (∫ s in Ioo (0 : ℝ) 1, g s) = i4ScaleLinProdZeroValue [t] v from hJ,
      show (∫ s in Ioo (0 : ℝ) 1, f s) = i4ScaleLinProdZeroValue u v from hI]
    simp [i4ScaleLinProdZeroValue]

end QED.ThreeLoopE

end
