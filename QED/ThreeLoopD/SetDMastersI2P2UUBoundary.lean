/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UURadial
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The boundary integral in the squared log-𝒰 moment

The last line variable (b) is replaced by (z=A^2/((A+b)(A+C))).
This makes the upper endpoint symmetric in the two free line bounds
and makes the logarithm depend on (A^2(1-z)/z).
-/

public section

open Real Set MeasureTheory
open scoped ENNReal

namespace QED.ThreeLoopD

/-- The boundary line integral with a finite upper limit. -/
theorem i2P2UUBoundary_eq {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    i2P2UUBoundary A B C =
      ∫⁻ z in Ioo 0 (A ^ 2 / ((A + B) * (A + C))), ENNReal.ofReal
        ((log (A ^ 2 * (1 - z) / z) ^ 2 + 6 * log (A ^ 2 * (1 - z) / z) + 14) /
          (A * (1 - z))) := by
  let D := A ^ 2 / (A + C)
  let r := D / (A + B)
  have hD : 0 < D := by dsimp [D]; positivity
  have hr : r = A ^ 2 / ((A + B) * (A + C)) := by
    unfold r D
    rw [div_div, mul_comm (A + C)]
  have AB : 0 < A + B := add_pos hA hB
  have AC : 0 < A + C := add_pos hA hC
  have r1 : r < 1 := by
    rw [hr, div_lt_one (mul_pos AB AC)]
    nlinarith [mul_pos hA hB, mul_pos hA hC, mul_pos hB hC]
  let g (z : ℝ) := D / z - A
  have himg : g '' Ioo 0 r = Ioi B := by
    ext b
    constructor
    · rintro ⟨z, ⟨hz0, hz1⟩, rfl⟩
      change B < D / z - A
      have q := (lt_div_iff₀ AB).mp hz1
      have := (lt_div_iff₀ hz0).mpr (by simpa only [mul_comm z] using q)
      linarith
    · intro hb
      have hb' : B < b := hb
      have hp : 0 < A + b := add_pos hA (hB.trans hb')
      refine ⟨D / (A + b), ⟨div_pos hD hp, ?_⟩, ?_⟩
      · exact div_lt_div_of_pos_left hD AB (by linarith)
      · unfold g
        field_simp [hD.ne', hp.ne']
        ring
  have hderiv : ∀ z ∈ Ioo 0 r, HasDerivWithinAt g (-D / z ^ 2) (Ioo 0 r) z := by
    intro z hz
    refine (((hasDerivAt_inv hz.1.ne').const_mul D).sub_const A).hasDerivWithinAt.congr_deriv ?_
    simp only [div_eq_mul_inv, neg_mul, mul_neg]
  have hinj : InjOn g (Ioo 0 r) := by
    intro x hx y hy he
    unfold g at he
    have e : D / x = D / y := by linarith
    rw [div_eq_mul_inv, div_eq_mul_inv] at e
    exact inv_injective (mul_left_cancel₀ hD.ne' e)
  unfold i2P2UUBoundary
  rw [← hr, ← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
  have hz0 := hz.1
  have hz1 := hz.2.trans r1
  have h1z := (sub_pos.mpr hz1).ne'
  have e1 : A + g z = D / z := by unfold g; ring
  have e2 : A * g z + (A + g z) * C = A ^ 2 * (1 - z) / z := by
    unfold g D
    field_simp [AC.ne', hz0.ne']
    ring
  have habs : |-D / z ^ 2| = D / z ^ 2 := by
    rw [neg_div, abs_neg, abs_of_nonneg (by positivity)]
  rw [e2, e1, habs, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hA.le]
  congr 1
  field_simp [hA.ne', hD.ne', hz0.ne', h1z]

end QED.ThreeLoopD
