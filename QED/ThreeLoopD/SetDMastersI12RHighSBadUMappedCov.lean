/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSParUExact
import QED.ThreeLoopD.SetDMastersI12RHighPt
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Set (d), master I₁₂: Möbius transport of the bulk moment

The fractional linear map cancels the Jacobian weight and turns the
original logarithm into the sum of two logarithms of affine terms.
-/

public section

open Set Real MeasureTheory

namespace QED.ThreeLoopD

private noncomputable def i12HSBadUMobMap (w v : ℝ) : ℝ := (1 + w) * v / (1 + w * v)

/-- Quadratic argument before changing the scale. -/
@[expose] noncomputable def i12HSBadUMobArg (w : ℝ) : ℝ := (w / (1 + w)) ^ 2

/-- Two logarithms which generate the coefficients of the bulk moment. -/
@[expose] noncomputable def i12HSBadUMobLog (s t : ℝ) : ℝ :=
  -log (1 - t) - log (1 - s * t)

private theorem i12HSBadUMobMap_deriv {w v : ℝ} (hd : 1 + w * v ≠ 0) :
    HasDerivAt (i12HSBadUMobMap w) ((1 + w) / (1 + w * v) ^ 2) v := by
  have ha := (hasDerivAt_id v).const_mul (1 + w)
  have hb := ((hasDerivAt_id v).const_mul w).const_add 1
  apply (ha.div hb hd).congr_deriv
  simp only [id_eq, mul_one]
  congr 1
  ring

private theorem i12HSBadUMobLog_eq {w v : ℝ} (hw : 0 ≤ w) (hv : v ∈ Ioo (0 : ℝ) 1) :
    i12HSBadUMobLog (i12HSBadUMobArg w) (i12HSBadUMobMap w v) = i12HSUL w v := by
  have h1 : 0 < 1 + w := by positivity
  have h2 : 0 < 1 + w * v := by positivity [hv.1]
  have h3 : 0 < 1 + w + w * v := by positivity [hv.1]
  have h4 : 0 < 1 - v := sub_pos.mpr hv.2
  have e1 : 1 - i12HSBadUMobMap w v = (1 - v) / (1 + w * v) := by
    unfold i12HSBadUMobMap
    field_simp [h2.ne']
    ring
  have e2 : 1 - i12HSBadUMobArg w * i12HSBadUMobMap w v =
      (1 + w + w * v) / ((1 + w) * (1 + w * v)) := by
    unfold i12HSBadUMobArg i12HSBadUMobMap
    field_simp [h1.ne', h2.ne']
    ring
  rw [i12HSBadUMobLog, e1, e2, log_div h4.ne' h2.ne',
    log_div h3.ne' (mul_ne_zero h1.ne' h2.ne'), log_mul h1.ne' h2.ne']
  unfold i12HSUL
  ring

private theorem i12HSBadUMob_integral_cov {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ} (hw : 0 ≤ w) (F : ℝ → E) :
    (∫ t in Ioo (0 : ℝ) 1, F t) =
      ∫ v in Ioo (0 : ℝ) 1,
        ((1 + w) / (1 + w * v) ^ 2) • F (i12HSBadUMobMap w v) := by
  let f := i12HSBadUMobMap w
  have h1 : 0 < 1 + w := by positivity
  have h2 (v : ℝ) (hv : 0 ≤ v) : 0 < 1 + w * v := by positivity
  have h0 : f 0 = 0 := by simp [f, i12HSBadUMobMap]
  have htop : f 1 = 1 := by simp [f, i12HSBadUMobMap, h1.ne']
  have hc : ContinuousOn f (Icc 0 1) := fun v hv =>
    (i12HSBadUMobMap_deriv (h2 v hv.1).ne').continuousAt.continuousWithinAt
  have hm : StrictMonoOn f (Icc 0 1) := by
    intro u hu v hv huv
    unfold f i12HSBadUMobMap
    apply (div_lt_div_iff₀ (h2 u hu.1) (h2 v hv.1)).2
    nlinarith [mul_pos h1 (sub_pos.mpr huv)]
  have he : f '' Ioo 0 1 = Ioo 0 1 := by
    rw [hc.image_Ioo_of_strictMonoOn zero_le_one hm, h0, htop]
  have hd : ∀ v ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt f ((1 + w) / (1 + w * v) ^ 2) (Ioo 0 1) v :=
    fun v hv => (i12HSBadUMobMap_deriv (h2 v hv.1.le).ne').hasDerivWithinAt
  conv_lhs => rw [← he]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd
    (hm.mono Ioo_subset_Icc_self).injOn]
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  rw [abs_of_nonneg (by positivity [h2 v hv.1.le])]

/-- Fixed-interval form of the normalized parametric integral. -/
theorem i12HSUParam_eq_mobius (ε : ℂ) {w : ℝ} (hw : 0 ≤ w) :
    i12HSUParam ε w = (((1 + w : ℝ) : ℂ) ^ 2)⁻¹ *
      ∫ t in Ioo (0 : ℝ) 1,
        Complex.exp ((i12HSBadUMobLog (i12HSBadUMobArg w) t : ℂ) * ε) := by
  rw [i12HSBadUMob_integral_cov hw, ← integral_const_mul, i12HSUParam, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  simp only [i12HSBadUMobLog_eq hw hv, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_pow]
  have h : ((1 + w : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp [h]

/-- The real moments transport by the same Jacobian. -/
theorem i12HSU_eq_mobius (n : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    i12HSU n w = ((1 + w) ^ 2)⁻¹ *
      ∫ t in Ioo (0 : ℝ) 1, i12HSBadUMobLog (i12HSBadUMobArg w) t ^ n / n.factorial := by
  rw [i12HSBadUMob_integral_cov hw, ← integral_const_mul, i12HSU, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  simp only [i12HSBadUMobLog_eq hw hv, smul_eq_mul]
  have h : (1 + w : ℝ) ≠ 0 := by positivity
  field_simp [h]

end QED.ThreeLoopD
