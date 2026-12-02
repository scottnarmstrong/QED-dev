/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSParU
import QED.ThreeLoopD.SetDMastersI12RHighPt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Set (d), master `I₁₂`: exact inner integrals in the bulk remainder

For the term containing `Φ₀(X/(1-X),Y)`, the inner integral after changing variables to
`z=X/((1-X)(1-u))` runs from `w/(1+w)` to `1`, where `z=w(1+w)`. The affine
substitution `u=1-v/(1+w)` identifies its logarithm with
`QED.ThreeLoopD.i12HSUL` in `QED/ThreeLoopD/SetDMastersI12RHighSParU.lean`.

For the term containing `Φ₀(X,Y)`, the corresponding change of variables
`z=X/(1-u)` gives an elementary power integral.
-/

public section

open Set MeasureTheory Complex

namespace QED.ThreeLoopD

/-- Inner kernel after transporting the term with `Φ₀(X/(1-X),Y)`. -/
@[expose] noncomputable def i12HSURaw (ε : ℂ) (z u : ℝ) : ℂ :=
  ((1 + z * (1 - u) : ℝ) : ℂ) ^ (2 * ε - 2) *
    ((u - z * (1 - u) ^ 2 : ℝ) : ℂ) ^ (-ε)

/-- The normalized complex parameter integral for the coefficients `i12HSU`. -/
@[expose] noncomputable def i12HSUParam (ε : ℂ) (w : ℝ) : ℂ :=
  ((1 + w : ℝ) : ℂ)⁻¹ *
    ∫ v in Ioo (0 : ℝ) 1, (((1 + w * v : ℝ) : ℂ) ^ 2)⁻¹ *
      exp ((i12HSUL w v : ℂ) * ε)

private theorem i12HSU_raw_affine (ε : ℂ) {w v : ℝ}
    (hw : 0 ≤ w) (hv : v ∈ Ioo (0 : ℝ) 1) :
    i12HSURaw ε (w * (1 + w)) (1 - v / (1 + w)) =
      (((1 + w * v : ℝ) : ℂ) ^ 2)⁻¹ * exp ((i12HSUL w v : ℂ) * ε) := by
  have hw₁ : 0 < 1 + w := by linarith
  have hv₁ : 0 < 1 - v := sub_pos.mpr hv.2
  have hdiv : 0 ≤ w * v / (1 + w) := by have := hv.1; positivity
  have hp : 0 < 1 + w * v := by nlinarith [mul_nonneg hw hv.1.le]
  have hq : 0 < 1 + w * v / (1 + w) := by linarith
  have hq' : 0 < 1 + w + w * v := by nlinarith [mul_nonneg hw hv.1.le]
  have he₁ : 1 + w * (1 + w) * (1 - (1 - v / (1 + w))) = 1 + w * v := by
    field_simp [hw₁.ne']
    ring
  have he₂ : (1 - v / (1 + w)) -
      w * (1 + w) * (1 - (1 - v / (1 + w))) ^ 2 =
        (1 - v) * (1 + w * v / (1 + w)) := by
    field_simp [hw₁.ne']
    ring
  unfold i12HSURaw
  rw [he₁, he₂, cpow_sub _ _ (ofReal_ne_zero.mpr hp.ne'), cpow_ofNat,
    i12_cpow_lin hp, i12_cpow_lin (mul_pos hv₁ hq), Real.log_mul hv₁.ne' hq.ne',
    show 1 + w * v / (1 + w) = (1 + w + w * v) / (1 + w) by field_simp [hw₁.ne'],
    Real.log_div hq'.ne' hw₁.ne', div_eq_mul_inv, mul_right_comm, ← exp_add]
  rw [mul_comm, i12HSUL]
  congr 2
  push_cast
  ring

/-- The positive term's exact inner integral in the `v` coordinates. -/
theorem i12HSUParam_eq_raw (ε : ℂ) {w : ℝ} (hw : 0 ≤ w) :
    i12HSUParam ε w = ∫ u in Ioo (w / (1 + w)) 1,
      i12HSURaw ε (w * (1 + w)) u := by
  have hp : 0 < 1 + w := by linarith
  have ha : w / (1 + w) < 1 := (div_lt_one hp).2 (by linarith)
  let f := i12HSURaw ε (w * (1 + w))
  have he : ∀ v : ℝ, 1 - v / (1 + w) = (-(1 + w)⁻¹) * v + 1 := by
    intro v
    rw [div_eq_mul_inv]
    ring
  have hb : -(1 + w)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hp.ne')
  have h : (∫ v in (0 : ℝ)..1, f (1 - v / (1 + w))) =
      (1 + w : ℝ) • (∫ u in (w / (1 + w))..1, f u) := by
    simp_rw [he]
    rw [intervalIntegral.integral_comp_mul_add f hb 1, mul_zero, zero_add, mul_one, inv_neg,
      inv_inv, show -(1 + w)⁻¹ + 1 = w / (1 + w) by field_simp [hp.ne']; ring,
      intervalIntegral.integral_symm (f := f) (w / (1 + w)) 1, neg_smul, smul_neg, neg_neg]
  simp only [intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le ha.le, integral_Ioc_eq_integral_Ioo, Complex.real_smul] at h
  have hcongr : (∫ v in Ioo (0 : ℝ) 1, f (1 - v / (1 + w))) =
      ∫ v in Ioo (0 : ℝ) 1, (((1 + w * v : ℝ) : ℂ) ^ 2)⁻¹ *
        exp ((i12HSUL w v : ℂ) * ε) := by
    exact setIntegral_congr_fun measurableSet_Ioo (fun v hv => i12HSU_raw_affine ε hw hv)
  rw [i12HSUParam, ← hcongr, h, ← mul_assoc, inv_mul_cancel₀ (ofReal_ne_zero.mpr hp.ne'),
    one_mul]

/-- The negative term's exact inner power integral. -/
theorem integral_i12HSUNeg {ε : ℂ} (hε : ε.re < 1) {z : ℝ} (hz : 0 ≤ z) :
    (∫ u in Ioo (z / (1 + z)) 1, ((u - z * (1 - u) : ℝ) : ℂ) ^ (-ε)) =
      ((1 + z : ℝ) : ℂ)⁻¹ / (1 - ε) := by
  have hp : 0 < 1 + z := by linarith
  have ha : z / (1 + z) < 1 := (div_lt_one hp).2 (by linarith)
  let f : ℝ → ℂ := fun u => ((u - z * (1 - u) : ℝ) : ℂ) ^ (-ε)
  have he : ∀ v : ℝ, (z + v) / (1 + z) = (1 + z)⁻¹ * v + z / (1 + z) := by
    intro v
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  have h : (∫ v in (0 : ℝ)..1, f ((z + v) / (1 + z))) =
      (1 + z : ℝ) • (∫ u in (z / (1 + z))..1, f u) := by
    simp_rw [he]
    rw [intervalIntegral.integral_comp_mul_add f (inv_ne_zero hp.ne'),
      mul_zero, zero_add, mul_one, inv_inv,
      show (1 + z)⁻¹ + z / (1 + z) = 1 by field_simp [hp.ne']]
  have hf : ∀ v : ℝ, f ((z + v) / (1 + z)) = (v : ℂ) ^ (-ε) := by
    intro v
    have e : (z + v) / (1 + z) - z * (1 - (z + v) / (1 + z)) = v := by
      field_simp [hp.ne']
      ring
    dsimp [f]
    rw [e]
  simp_rw [hf] at h
  have hn : (-ε).re > -1 := by rw [neg_re]; linarith
  rw [integral_cpow (Or.inl hn), ofReal_one, one_cpow, ofReal_zero,
    zero_cpow (by
      intro h'
      have h'' := congrArg Complex.re h'
      simp only [add_re, neg_re, one_re, zero_re] at h''
      linarith), sub_zero, neg_add_eq_sub] at h
  simp only [intervalIntegral.integral_of_le ha.le, integral_Ioc_eq_integral_Ioo,
    Complex.real_smul] at h
  change (∫ u in Ioo (z / (1 + z)) 1, f u) = _
  rw [div_eq_mul_inv (((1 + z : ℝ) : ℂ)⁻¹), ← one_div (1 - ε), h, ← mul_assoc,
    inv_mul_cancel₀ (ofReal_ne_zero.mpr hp.ne'), one_mul]

end QED.ThreeLoopD
