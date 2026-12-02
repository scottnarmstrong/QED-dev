/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadR1Elem
import Mathlib.MeasureTheory.Function.JacobianOneDim
import QED.ThreeLoopD.SetDMastersI12RHighSGood
import QED.ThreeLoopD.SetDMastersI12RHighPt

/-!
# Set (d), master `I₁₂`: beta fibre of `E₃`

After fixing `x=ut` in the two-dimensional integral of
`QED/ThreeLoopD/SetDMastersI12RHighSBadR1Elem.lean`, the change
`t=x/(1-(1-x)v)` isolates an ordinary beta integral.
-/

public section

open Set MeasureTheory Complex

namespace QED.ThreeLoopD

/-- The remaining one-dimensional `E₃` kernel after the beta fibre. -/
@[expose] noncomputable def i12HSE3Reduced (ε : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (2 * ε - 1) * ((1 - x : ℝ) : ℂ) ^ (2 - 3 * ε) * i12HSE3Bracket ε x

private noncomputable def i12HSE3T (x v : ℝ) : ℝ := x / (1 - (1 - x) * v)

private noncomputable def i12HSE3J (x v : ℝ) : ℝ := (1 - x) * i12HSE3T x v ^ 2 / x

private theorem i12HSE3T_denom {x v : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    0 < 1 - (1 - x) * v := by
  have h := mul_le_mul_of_nonneg_left hv.2 (sub_pos.mpr hx.2).le
  linarith [hx.1]

private theorem hasDerivAt_i12HSE3T {x v : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (i12HSE3T x) (i12HSE3J x v) v := by
  have hn := (i12HSE3T_denom hx hv).ne'
  have h := (((hasDerivAt_id v).const_mul (1 - x)).const_sub 1)
  refine ((hasDerivAt_const v x).div h hn).congr_deriv ?_
  simp only [i12HSE3J, i12HSE3T, id_eq, mul_one]
  field_simp [hx.1.ne', hn]
  ring

private theorem i12HSE3T_mono {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (i12HSE3T x) (Icc 0 1) := by
  intro v hv w hw h
  have h₀ := i12HSE3T_denom hx hv
  have h₁ := i12HSE3T_denom hx hw
  have h₂ := mul_lt_mul_of_pos_left h (sub_pos.mpr hx.2)
  unfold i12HSE3T
  exact div_lt_div_of_pos_left hx.1 h₁ (by linarith)

private theorem i12HSE3T_image {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSE3T x '' Ioo 0 1 = Ioo x 1 := by
  have hc : ContinuousOn (i12HSE3T x) (Icc 0 1) :=
    fun v hv => (hasDerivAt_i12HSE3T hx hv).continuousAt.continuousWithinAt
  have h₀ : i12HSE3T x 0 = x := by simp [i12HSE3T]
  have h₁ : i12HSE3T x 1 = 1 := by
    simp only [i12HSE3T, mul_one, sub_sub_cancel]
    exact div_self hx.1.ne'
  rw [hc.image_Ioo_of_strictMonoOn zero_le_one (i12HSE3T_mono hx), h₀, h₁]

private theorem i12HSE3_fibre_point (ε : ℂ) {x v : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    ((i12HSE3J x v : ℝ) : ℂ) * (i12HSE3Kernel ε (i12HSE3T x v)
      (x / i12HSE3T x v) / (i12HSE3T x v : ℂ)) =
      i12HSE3Reduced ε x * ((v : ℂ) ^ (1 - 2 * ε) * ((1 - v : ℝ) : ℂ) ^ (-ε)) := by
  let t := i12HSE3T x v
  have hD := i12HSE3T_denom hx (Ioo_subset_Icc_self hv)
  have ht : 0 < t := div_pos hx.1 hD
  have hx₁ := sub_pos.mpr hx.2
  have hv₁ := sub_pos.mpr hv.2
  have hJ : 0 < i12HSE3J x v :=
    div_pos (mul_pos hx₁ (sq_pos_of_pos ht)) hx.1
  have ht₁ : 1 - t = (1 - x) * (1 - v) * t / x := by
    dsimp [t, i12HSE3T]
    field_simp [hD.ne', hx.1.ne']
    ring
  have ht₂ : 0 < 1 - t := by
    rw [ht₁]
    exact div_pos (mul_pos (mul_pos hx₁ hv₁) ht) hx.1
  have hu : 0 < x / t := div_pos hx.1 ht
  have hu₁ : 1 - x / t = (1 - x) * v := by
    dsimp [t, i12HSE3T]
    field_simp [hD.ne', hx.1.ne']
    ring
  have hu₂ : 0 < 1 - x / t := by rw [hu₁]; exact mul_pos hx₁ hv.1
  have hxt : x / t * t = x := div_mul_cancel₀ _ ht.ne'
  have hExpJ : ((i12HSE3J x v : ℝ) : ℂ) = exp (Real.log (i12HSE3J x v) : ℂ) := by
    rw [← ofReal_exp, Real.exp_log hJ]
  have hExpT : (t : ℂ)⁻¹ = exp (-(Real.log t : ℂ)) := by
    rw [exp_neg, ← ofReal_exp, Real.exp_log ht]
  change ((i12HSE3J x v : ℝ) : ℂ) * (i12HSE3Kernel ε t (x / t) / (t : ℂ)) = _
  unfold i12HSE3Kernel i12HSE3Reduced
  rw [hxt, div_eq_mul_inv, hExpJ, hExpT]
  have hE : exp (Real.log (i12HSE3J x v) : ℂ) *
      ((t : ℂ) ^ (2 * ε - 1) * ((1 - t : ℝ) : ℂ) ^ (-ε) *
        (((x / t : ℝ) : ℂ) ^ ε * ((1 - x / t : ℝ) : ℂ) ^ (1 - 2 * ε))) *
        exp (-(Real.log t : ℂ)) =
      (x : ℂ) ^ (2 * ε - 1) * ((1 - x : ℝ) : ℂ) ^ (2 - 3 * ε) *
        ((v : ℂ) ^ (1 - 2 * ε) * ((1 - v : ℝ) : ℂ) ^ (-ε)) := by
    rw [i12_cpow_lin ht, i12_cpow_lin ht₂, i12_cpow_lin hu, i12_cpow_lin hu₂,
      i12_cpow_lin hx.1, i12_cpow_lin hx₁, i12_cpow_lin hv.1, i12_cpow_lin hv₁]
    simp only [← exp_add]
    congr 1
    rw [ht₁, hu₁]
    have hj : i12HSE3J x v = (1 - x) * t ^ 2 / x := rfl
    rw [hj, Real.log_div (mul_ne_zero hx₁.ne' (pow_ne_zero _ ht.ne')) hx.1.ne',
      Real.log_mul hx₁.ne' (pow_ne_zero _ ht.ne'), Real.log_pow,
      Real.log_div (mul_ne_zero (mul_ne_zero hx₁.ne' hv₁.ne') ht.ne') hx.1.ne',
      Real.log_mul (mul_ne_zero hx₁.ne' hv₁.ne') ht.ne', Real.log_mul hx₁.ne' hv₁.ne',
      Real.log_div hx.1.ne' ht.ne', Real.log_mul hx₁.ne' hv.1.ne']
    push_cast
    ring
  linear_combination i12HSE3Bracket ε x * hE

/-- Exact beta evaluation of the `t` fibre at fixed `x=ut`. -/
theorem integral_i12HSE3_fibre {ε : ℂ} (h1 : ε.re < 1 / 3)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (∫ t in Ioo x 1, i12HSE3Kernel ε t (x / t) / (t : ℂ)) =
      i12HSE3Reduced ε x * i12HSBeta (2 - 2 * ε) (1 - ε) := by
  have hd : ∀ v ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (i12HSE3T x) (i12HSE3J x v) (Ioo 0 1) v :=
    fun v hv => (hasDerivAt_i12HSE3T hx (Ioo_subset_Icc_self hv)).hasDerivWithinAt
  have hinj := ((i12HSE3T_mono hx).mono Ioo_subset_Icc_self).injOn
  have he : ∀ v ∈ Ioo (0 : ℝ) 1, |i12HSE3J x v| •
      (i12HSE3Kernel ε (i12HSE3T x v) (x / i12HSE3T x v) / (i12HSE3T x v : ℂ)) =
        i12HSE3Reduced ε x * ((v : ℂ) ^ (1 - 2 * ε) * ((1 - v : ℝ) : ℂ) ^ (-ε)) := by
    intro v hv
    have hJ : 0 ≤ i12HSE3J x v := by
      have h₁ := sub_pos.mpr hx.2
      have h₂ := hx.1
      unfold i12HSE3J
      positivity
    rw [abs_of_nonneg hJ, Complex.real_smul]
    exact i12HSE3_fibre_point ε hx hv
  rw [← i12HSE3T_image hx, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj,
    setIntegral_congr_fun measurableSet_Ioo he, integral_const_mul]
  have h₁ : -1 < (1 - 2 * ε).re := by
    simp only [sub_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    linarith
  have h₂ : -1 < (-ε).re := by rw [neg_re]; linarith
  rw [(i12HS_beta_unit h₁ h₂).2, i12HSBeta,
    show 1 - 2 * ε + 1 = 2 - 2 * ε by ring, show -ε + 1 = 1 - ε by ring]

end QED.ThreeLoopD
