/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkScale
import QED.ThreeLoopD.SetDMastersI12RHighPt

/-!
# Set (d), master I₁₂: factorization of the normalized bulk integrand

Combining complex powers in the inverse square-root variable yields
a rational prefactor and one exponential of real logarithms.
-/

public section

open Set Complex

namespace QED.ThreeLoopD

/-- Real slope of the exponential in the normalized bulk integrand. -/
@[expose] noncomputable def i12HSBadBulkSlope (x : ℝ) : ℝ :=
  -2 * Real.log 2 + 2 * Real.log (i12HSBadKUnit x) + 2 * Real.log x

/-- Rational scalar prefactor of the normalized bulk integrand. -/
@[expose] noncomputable def i12HSBadBulkRational (x : ℝ) : ℝ :=
  8 / (x ^ 3 * i12HSBadKUnit x ^ 2)

private theorem i12HSBadBulk_log_prod {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Real.log (4 * x ^ 2) + Real.log (i12HSBadKScale x) =
      Real.log (i12HSBadKUnit x) := by
  rw [← Real.log_mul (by positivity [hx.1]) (i12HSBad_KScale_pos hx).ne']
  congr 1
  unfold i12HSBadKScale i12HSBadKUnit
  field_simp [hx.1.ne']

private theorem i12HSBadBulkPref_product {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (e : ℂ) :
    ((1 / (2 * x ^ 3) : ℝ) : ℂ) * i12HSBadKPref x e *
      (i12HSBadKScale x : ℂ) ^ (2 * e - 1) =
    (i12HSBadBulkRational x : ℂ) * exp ((i12HSBadBulkSlope x : ℂ) * e) := by
  let z := i12HSBadKScale x
  let b : ℝ := 4 * x ^ 2
  let q := i12HSBadKUnit x
  have hz : 0 < z := i12HSBad_KScale_pos hx
  have hb : 0 < b := by unfold b; positivity [hx.1]
  have hq : 0 < q := i12HSBadKUnit_pos hx
  have h4 : 0 < (4 : ℝ) := by norm_num
  have hbz : b * z = q := by
    unfold b z q i12HSBadKScale i12HSBadKUnit
    field_simp [hx.1.ne']
  have hlog := i12HSBadBulk_log_prod hx
  change Real.log b + Real.log z = Real.log q at hlog
  have hlogb : Real.log b = 2 * Real.log 2 + 2 * Real.log x := by
    unfold b
    rw [Real.log_mul h4.ne' (by positivity [hx.1]), Real.log_pow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hA : (4 : ℂ) ^ (-(2 * e - 2)) =
      (4 : ℂ) ^ (2 : ℕ) * exp ((Real.log 4 : ℂ) * (-2 * e)) := by
    rw [show -(2 * e - 2) = 2 + (-2 * e) by ring, cpow_add _ _ (by norm_num)]
    norm_cast
    rw [← ofReal_ofNat (n := 4), i12_cpow_lin h4]
  have hB : (b : ℂ) ^ (-(2 - 3 * e)) =
      exp ((Real.log b : ℂ) * (3 * e)) / (b : ℂ) ^ (2 : ℕ) := by
    rw [show -(2 - 3 * e) = 3 * e - 2 by ring, cpow_sub _ _ (ofReal_ne_zero.mpr hb.ne'),
      i12_cpow_lin hb]
    norm_cast
  have hExp : exp ((Real.log 4 : ℂ) * (-2 * e)) *
      exp ((Real.log b : ℂ) * (3 * e)) * exp (((2 * Real.log z : ℝ) : ℂ) * e) =
      exp ((i12HSBadBulkSlope x : ℂ) * e) := by
    rw [← exp_add, ← exp_add]
    congr 1
    have H : -2 * Real.log 4 + 3 * Real.log b + 2 * Real.log z = i12HSBadBulkSlope x := by
      unfold i12HSBadBulkSlope
      change _ = -2 * Real.log 2 + 2 * Real.log q + 2 * Real.log x
      linarith
    have hH := congrArg ofReal H
    push_cast at hH ⊢
    linear_combination e * hH
  unfold i12HSBadKPref
  change ((1 / (2 * x ^ 3) : ℝ) : ℂ) *
    ((4 : ℂ) ^ (-(2 * e - 2)) * (b : ℂ) ^ (-(2 - 3 * e)) / (z : ℂ)) *
    (z : ℂ) ^ (2 * e - 1) = _
  rw [hA, hB, i12_cpow_two_mul_sub_one hz]
  calc
    _ = ((8 / (x ^ 3 * (b * z) ^ 2) : ℝ) : ℂ) *
        (exp ((Real.log 4 : ℂ) * (-2 * e)) * exp ((Real.log b : ℂ) * (3 * e)) *
          exp (((2 * Real.log z : ℝ) : ℂ) * e)) := by
      push_cast
      field_simp [ofReal_ne_zero.mpr hx.1.ne', ofReal_ne_zero.mpr hb.ne',
        ofReal_ne_zero.mpr hz.ne']
      ring
    _ = _ := by rw [hExp, hbz]; rfl

/-- The regulator-cleared model written with its rational and exponential factors grouped. -/
theorem i12HSBadBulkCleared_factor (m : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (e : ℂ) :
    i12HSBadBulkCleared m x e = (i12HSBadBulkRational x : ℂ) *
      (exp ((i12HSBadBulkSlope x : ℂ) * e) *
        (i12HSBadKBaseNormalized e *
          i12HSBadKBracket e x (i12HSBadKFPoly m e x) (i12HSBadKSPoly m e x) -
          e * ((x : ℂ) ^ 2) ^ (2 - 3 * e) * i12HSBadKScalar e) * i12HSBadBulkU x e) := by
  unfold i12HSBadBulkCleared i12HSBadKModel
  have hF := i12HSBadBulkPref_product hx e
  linear_combination hF *
    (i12HSBadKBaseNormalized e *
      i12HSBadKBracket e x (i12HSBadKFPoly m e x) (i12HSBadKSPoly m e x) -
      e * ((x : ℂ) ^ 2) ^ (2 - 3 * e) * i12HSBadKScalar e) * i12HSBadBulkU x e

end QED.ThreeLoopD
