/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2ScaleDerivValue

/-!
# Set (e), master I₄: the quadratic coefficient as a closed double integral

The scale integrals of the quadratic polynomial, photon correction,
and correction derivative are definite logarithm and trilogarithm
expressions. Their assembly excludes three reciprocal values at each
fixed ray, all of which are null fibers.
-/

@[expose] public section

open MeasureTheory Set Real

namespace QED.ThreeLoopE

/-- The quadratic scale integral expressed via definite polylogarithm values. -/
noncomputable def i4P2ScaleClosed (z p : ℝ) : ℝ :=
  let K := z * (1 - z)
  let H := K / p
  let d := 1 - H
  K⁻¹ * (i4ScalePairApply (i4P2ScalePolyValue z p) p d -
    6 * i4ScalePairApply (i4P2ScaleCorrValue z p) p d +
    (6 / H) * (i4P2ScaleCorrZeroValue z p + p * i4P2ScaleCorrValue z p p -
      i4P2ScaleDerivValue z p + i4P2ScaleCorrection z p 1 / (1 - p)))

private theorem i4P2_scale_closed_eq {z p : ℝ} (hz : z ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1)
    (hzp : p ≠ z) (hcp : p ≠ 1 - z) (hK : p ≠ z * (1 - z)) :
    i4P2ScaleReduced z p = i4P2ScaleClosed z p := by
  let H := z * (1 - z) / p
  let d := 1 - H
  have hd : d < 1 := sub_lt_self 1 (div_pos (mul_pos hz.1 (sub_pos.mpr hz.2)) hp.1)
  have hd0 : d ≠ 0 := by
    intro h
    apply hK
    have e : z * (1 - z) / p = 1 := by dsimp [d, H] at h; linarith
    have he := (div_eq_iff hp.1.ne').1 e
    simpa only [one_mul] using he.symm
  have hne : p ≠ d := by
    intro h
    have e : p * p = p - z * (1 - z) := by
      calc
        p * p = d * p := congrArg (· * p) h
        _ = p - z * (1 - z) := by
          unfold d H
          rw [sub_mul, one_mul, div_mul_cancel₀ _ hp.1.ne']
    have hv : (p - z) * (p - (1 - z)) = 0 := by linear_combination e
    exact (mul_eq_zero.mp hv).elim ((sub_ne_zero.mpr hzp) ·) ((sub_ne_zero.mpr hcp) ·)
  have hF := (i4P2_scale_correction_regular hz hp).1
  have hI : IntegrableOn (i4P2ScaleCorrection z p) (Ioo 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hF
    have hh := hF.continuousOn_mul (continuousOn_id (s := uIcc 0 1))
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hh
    refine hh.congr_fun ?_ measurableSet_Ioo
    intro s hs
    exact mul_div_cancel₀ _ hs.1.ne'
  unfold i4P2ScaleReduced i4P2ScaleClosed
  dsimp only
  rw [i4_scale_integral_pair hp.2 hd hne (i4P2_scale_poly_integrable hp),
    i4_scale_integral_pair hp.2 hd hne hI,
    i4P2_scale_poly_value hp hp.2 hp.1.ne', i4P2_scale_poly_value hp hd hd0,
    i4P2_scale_correction_value hz hp hp.2 hp.1.ne', i4P2_scale_correction_value hz hp hd hd0,
    i4P2_scale_correction_zero_value hz hp, i4P2_scale_deriv_value hz hp hzp hcp hne hd0]
  rfl

/-- The second derivative with the scale integral evaluated in closed form. -/
theorem i4P2_ScaleClosed :
    iteratedDeriv 2 i4PInt 0 =
      ((∫ z in Ioo (0 : ℝ) 1, ∫ p in Ioo (0 : ℝ) 1, i4P2ScaleClosed z p : ℝ) : ℂ) := by
  rw [i4P2_RadialScaleReduced]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro z hz
  dsimp only
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    (volume.restrict (Ioo (0 : ℝ) 1)).ae_ne z,
    (volume.restrict (Ioo (0 : ℝ) 1)).ae_ne (1 - z),
    (volume.restrict (Ioo (0 : ℝ) 1)).ae_ne (z * (1 - z))] with p hp h₁ h₂ h₃
  exact i4P2_scale_closed_eq hz hp h₁ h₂ h₃

end QED.ThreeLoopE

end
