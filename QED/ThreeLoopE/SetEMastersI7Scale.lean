/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI7WeightFour
public import QED.TwoLoop.UnitXCloseDilog
import QED.ThreeLoopD.SetDMastersI3FValXInt
import QED.Polylog.ExtraIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The one-dimensional scale kernel for the dotted I7

A reciprocal map between the open unit interval and the positive half-line
gives the dilogarithm kernel. The integral representation gives its sign
and its monotonicity under scaling.
-/

public section

open MeasureTheory Set Real QED.Polylog QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

/-- The scale kernel on the positive half-line. -/
@[expose] noncomputable def i7ScaleK (z : ℝ) : ℝ := π ^ 2 / 6 - dilogI (1 - 1 / z)

private theorem i7_integral_log_scaled {a : ℝ} (ha : a < 1) :
    IntervalIntegrable (fun y => log (1 - a * y) / y) volume 0 1 ∧
      (∫ y in (0 : ℝ)..1, log (1 - a * y) / y) = -dilogI a := by
  by_cases ha₀ : a = 0
  · subst a
    simp
  have hc : ContinuousOn (fun y : ℝ => a * dilogKer (a * y)) (uIcc 0 1) := by
    refine continuousOn_const.mul (continuousOn_dilogKer.comp (by fun_prop) ?_)
    rw [uIcc_of_le zero_le_one]
    intro y hy
    change a * y < 1
    by_cases h : 0 ≤ a
    · exact (mul_le_of_le_one_right h hy.2).trans_lt ha
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hy.1).trans_lt one_pos
  have he (y : ℝ) (hy : y ∈ uIoo 0 1) :
      a * dilogKer (a * y) = log (1 - a * y) / y := by
    rw [uIoo_of_le zero_le_one] at hy
    rw [dilogKer, ite_eq_right (mul_ne_zero ha₀ hy.1.ne')]
    field_simp
  refine ⟨hc.intervalIntegrable.congr_uIoo he, ?_⟩
  rw [← intervalIntegral.integral_congr_uIoo he, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left dilogKer ha₀]
  simp [dilogI, smul_eq_mul, ha₀]

private theorem i7_scale_map_image {z : ℝ} (hz : 0 < z) :
    (fun y => z * (1 - y) / y) '' Ioo 0 1 = Ioi 0 := by
  ext p
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact div_pos (mul_pos hz (sub_pos.mpr hy.2)) hy.1
  · intro hp
    have hp₀ : 0 < p := hp
    refine ⟨z / (z + p), ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩, ?_⟩
    dsimp only
    field_simp
    ring

private theorem i7_scale_map_inj {z : ℝ} (hz : 0 < z) :
    InjOn (fun y => z * (1 - y) / y) (Ioo 0 1) := by
  intro x hx y hy he
  have he' := (div_eq_div_iff hx.1.ne' hy.1.ne').mp he
  have he'' : z * x = z * y := by linear_combination -he'
  exact mul_left_cancel₀ hz.ne' he''

private theorem i7_scale_map_deriv {z y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun y => z * (1 - y) / y) (-z / y ^ 2) y := by
  have ho : HasDerivAt (fun y : ℝ => 1 - y) (-1) y := by
    simpa using (hasDerivAt_id' y).const_sub 1
  refine ((ho.const_mul z).div (hasDerivAt_id' y) hy).congr_deriv ?_
  ring

private theorem i7_scale_map_density {z y : ℝ} (hz : 0 < z) (hy : y ∈ Ioo (0 : ℝ) 1) :
    |(-z / y ^ 2)| * (log (1 + 1 / (z * (1 - y) / y)) / (z * (1 - y) / y + z)) =
      log (1 - (1 - 1 / z) * y) / y - log (1 - y) / y := by
  have hy₀ : 0 < y := hy.1
  have hy₁ : 0 < 1 - y := sub_pos.mpr hy.2
  have hnum : 0 < 1 - (1 - 1 / z) * y := by
    have h : 0 < y / z := by positivity
    linarith [show (1 - 1 / z) * y = y - y / z by ring]
  rw [neg_div, abs_neg, abs_of_pos (by positivity)]
  rw [show 1 + 1 / (z * (1 - y) / y) = (1 - (1 - 1 / z) * y) / (1 - y) by
      field_simp; ring,
    log_div hnum.ne' hy₁.ne',
    show z * (1 - y) / y + z = z / y by field_simp; ring]
  field_simp

/-- The scale kernel is the integral of a positive logarithmic density. -/
theorem integral_i7ScaleK {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun p => log (1 + 1 / p) / (p + z)) (Ioi 0) ∧
      (∫ p in Ioi 0, log (1 + 1 / p) / (p + z)) = i7ScaleK z := by
  let f (p : ℝ) := log (1 + 1 / p) / (p + z)
  let T (y : ℝ) := z * (1 - y) / y
  let td (y : ℝ) := -z / y ^ 2
  let g (y : ℝ) := log (1 - (1 - 1 / z) * y) / y - log (1 - y) / y
  have hT : T '' Ioo 0 1 = Ioi 0 := i7_scale_map_image hz
  have hInj : InjOn T (Ioo 0 1) := i7_scale_map_inj hz
  have hderiv (y : ℝ) (hy : y ∈ Ioo 0 1) :
      HasDerivWithinAt T (td y) (Ioo 0 1) y := (i7_scale_map_deriv hy.1.ne').hasDerivWithinAt
  have hG (y : ℝ) (hy : y ∈ Ioo 0 1) : |td y| • f (T y) = g y := i7_scale_map_density hz hy
  obtain ⟨hi, hv⟩ := i7_integral_log_scaled (show 1 - 1 / z < 1 by linarith [one_div_pos.mpr hz])
  obtain ⟨hi', hv'⟩ := intervalIntegrable_and_integral_log_one_sub_div
  have hg : IntervalIntegrable g volume 0 1 := hi.sub hi'
  have hgI : IntegrableOn g (Ioo 0 1) := hg.1.mono_set Ioo_subset_Ioc_self
  constructor
  · change IntegrableOn f (Ioi 0)
    rw [← hT, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hInj]
    exact (integrableOn_congr_fun hG measurableSet_Ioo).mpr hgI
  · change (∫ p in Ioi 0, f p) = i7ScaleK z
    rw [← hT, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hInj,
      setIntegral_congr_fun measurableSet_Ioo hG,
      setIntegral_congr_set (Ioo_ae_eq_Ioc : Ioo (0 : ℝ) 1 =ᵐ[volume] Ioc 0 1),
      ← intervalIntegral.integral_of_le zero_le_one]
    dsimp only [g]
    rw [intervalIntegral.integral_sub hi hi', hv, hv']
    unfold i7ScaleK
    ring

/-- Landen's identity for the scale kernel. -/
theorem i7ScaleK_eq_unit {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) : i7ScaleK z = i7UnitK z := by
  have hx : 1 - z ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have he := QED.ThreeLoopD.i3X_dilogI_landen hx
  rw [sub_sub_cancel, dilogI_eq_Li₂ (show 1 - z ∈ Ioo (-1 : ℝ) 1 from
    ⟨by linarith [hx.1], hx.2⟩)] at he
  unfold i7ScaleK i7UnitK
  rw [show 1 - 1 / z = -((1 - z) / z) by field_simp [hz.1.ne']; ring, he]
  ring

/-- The scale kernel also has a unit-interval expression after inversion. -/
theorem i7ScaleK_inv_eq {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    i7ScaleK (1 / z) = π ^ 2 / 6 - Li₂ (1 - z) := by
  have hx : 1 - z ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hz.2], by linarith [hz.1]⟩
  rw [i7ScaleK, one_div, one_div, inv_inv, dilogI_eq_Li₂ hx]

/-- The scale kernel is nonnegative on its integration domain. -/
theorem i7ScaleK_nonneg {z : ℝ} (hz : 0 < z) : 0 ≤ i7ScaleK z := by
  rw [← (integral_i7ScaleK hz).2]
  apply setIntegral_nonneg measurableSet_Ioi
  intro p hp
  have hp₀ : 0 < p := hp
  exact div_nonneg (log_nonneg (le_add_of_nonneg_right (by positivity))) (by positivity)

/-- Continuity of the scale kernel away from zero. -/
theorem continuousOn_i7ScaleK : ContinuousOn i7ScaleK (Ioi 0) := by
  unfold i7ScaleK
  refine continuousOn_const.sub ?_
  have hd : ContinuousOn dilogI (Iio 1) := fun _ hx =>
    (hasDerivAt_dilogI hx).continuousAt.continuousWithinAt
  refine hd.comp (continuousOn_const.sub (continuousOn_const.div continuousOn_id
    fun _ hx => (mem_Ioi.mp hx).ne')) ?_
  intro x hx
  exact sub_lt_self _ (one_div_pos.mpr hx)

/-- Scaling the positive density in the denominator increases its kernel. -/
theorem i7ScaleK_le_scale {z h : ℝ} (hz : 0 < z) (hh : 0 < h) (hh₁ : h ≤ 1) :
    i7ScaleK z ≤ h⁻¹ * i7ScaleK (z / h) := by
  obtain ⟨hi, hv⟩ := integral_i7ScaleK hz
  obtain ⟨hj, hw⟩ := integral_i7ScaleK (div_pos hz hh)
  rw [← hv, ← hw, ← integral_const_mul]
  apply setIntegral_mono_on hi (hj.const_mul _) measurableSet_Ioi
  intro p hp
  have hp₀ : 0 < p := hp
  have hn : 0 ≤ log (1 + 1 / p) := log_nonneg (le_add_of_nonneg_right (by positivity))
  have he : h⁻¹ * (log (1 + 1 / p) / (p + z / h)) = log (1 + 1 / p) / (h * p + z) := by
    field_simp
  rw [he]
  exact div_le_div_of_nonneg_left hn (by positivity)
    (by nlinarith [mul_le_of_le_one_left hp₀.le hh₁])

/-- Rescaling the variable of integration in the scale kernel. -/
theorem integral_i7ScaleK_rescaled {R Z : ℝ} (hR : 0 < R) (hZ : 0 < Z) :
    IntegrableOn (fun p => log (1 + R / p) / (p + Z)) (Ioi 0) ∧
      (∫ p in Ioi 0, log (1 + R / p) / (p + Z)) = i7ScaleK (Z / R) := by
  let f (p : ℝ) := log (1 + R / p) / (p + Z)
  let g (p : ℝ) := log (1 + 1 / p) / (p + Z / R)
  have he (p : ℝ) (hp : p ∈ Ioi 0) : |R| • f (R * p) = g p := by
    have hp₀ : 0 < p := hp
    rw [abs_of_pos hR]
    dsimp only [smul_eq_mul, f, g]
    rw [show R / (R * p) = 1 / p by field_simp]
    field_simp
  have hD (p : ℝ) (_hp : p ∈ Ioi 0) :
      HasDerivWithinAt (fun p => R * p) R (Ioi 0) p :=
    (((hasDerivAt_id' p).const_mul R).congr_deriv (mul_one R)).hasDerivWithinAt
  have hI : InjOn (fun p => R * p) (Ioi 0) :=
    fun _ _ _ _ h => mul_left_cancel₀ hR.ne' h
  have hS : (fun p => R * p) '' Ioi 0 = Ioi 0 := by rw [image_mul_left_Ioi hR, mul_zero]
  obtain ⟨hi, hv⟩ := integral_i7ScaleK (div_pos hZ hR)
  constructor
  · change IntegrableOn f (Ioi 0)
    rw [← hS, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hD hI]
    exact (integrableOn_congr_fun he measurableSet_Ioi).mpr hi
  · change (∫ p in Ioi 0, f p) = _
    rw [← hS, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hD hI,
      setIntegral_congr_fun measurableSet_Ioi he]
    exact hv

end QED.ThreeLoopE
