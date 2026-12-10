/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2ScaleLi2Value
public import QED.ThreeLoopE.SetEMastersI4P1ScalePole

/-!
# Set (e), master I₄: the quadratic scale basis

The simple-pole moments from the trilogarithm formulas are normalized to
the positive affine denominators used by the radial chart. A second
integration by parts evaluates the double-pole term in the derivative
of the photon correction.
-/

@[expose] public section

open MeasureTheory Set Real QED.Polylog

namespace QED.ThreeLoopE

theorem i4_scale_affine_pole_location {a : ℝ} (ha : a < 1) (ha0 : a ≠ 0) :
    1 / a < 0 ∨ 1 < 1 / a := by
  rcases lt_or_gt_of_ne ha0 with h | h
  · exact Or.inl (div_neg_of_pos_of_neg zero_lt_one h)
  · exact Or.inr ((lt_div_iff₀ h).2 (by simpa using ha))

private theorem i4_integral_scale_pole_factor {a : ℝ} (ha : a ≠ 0) (f : ℝ → ℝ) :
    (∫ s in Ioo (0 : ℝ) 1, f s / (1 - a * s)) =
      -(1 / a) * ∫ s in Ioo (0 : ℝ) 1, f s / (s - 1 / a) := by
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s _
  dsimp only
  have he : 1 - a * s = -a * (s - 1 / a) := by field_simp; ring
  rw [he, div_mul_eq_div_div]
  simp only [div_eq_mul_inv, inv_neg, one_mul]
  ring

/-- The scale-log square over a positive affine denominator. -/
noncomputable def i4ScaleSqValue (a : ℝ) : ℝ := -(1 / a) * i4LogSqPolePrim (1 / a) 1

/-- A mixed scale log over a positive affine denominator. -/
noncomputable def i4ScaleSqMixedValue (a b : ℝ) : ℝ :=
  -(1 / a) * i4ScaleMixedLogPoleValue b (1 / a)

/-- Two affine logs over a positive affine denominator. -/
noncomputable def i4ScaleSqAffineValue (a b c : ℝ) : ℝ :=
  -(1 / a) * i4ScaleAffineProductValue b c (1 / a)

/-- A photon dilogarithm over a positive affine denominator. -/
noncomputable def i4ScaleAffineDilogValue (z p a : ℝ) : ℝ :=
  -(1 / a) * i4ScaleDilogPoleValue z p (1 / a)

theorem i4_integral_scale_sq_value {a : ℝ} (ha : a < 1) (ha0 : a ≠ 0) :
    (∫ s in Ioo (0 : ℝ) 1, log s ^ 2 / (1 - a * s)) = i4ScaleSqValue a := by
  rw [i4_integral_scale_pole_factor ha0, i4_scale_log_sq_nonzero_pole_value
    (i4_scale_affine_pole_location ha ha0), i4ScaleSqValue]

theorem i4_integral_scale_sq_mixed_value {a b : ℝ} (ha : a < 1) (ha0 : a ≠ 0) (hb : b < 1) :
    (∫ s in Ioo (0 : ℝ) 1, log s * log (1 - b * s) / (1 - a * s)) =
      i4ScaleSqMixedValue a b := by
  rw [i4_integral_scale_pole_factor ha0, i4_scale_mixed_nonzero_pole_value hb
    (i4_scale_affine_pole_location ha ha0), i4ScaleSqMixedValue]

theorem i4_integral_scale_sq_affine_value {a b c : ℝ} (ha : a < 1) (ha0 : a ≠ 0)
    (hb : b < 1) (hc : c < 1) :
    (∫ s in Ioo (0 : ℝ) 1, log (1 - b * s) * log (1 - c * s) / (1 - a * s)) =
      i4ScaleSqAffineValue a b c := by
  rw [i4_integral_scale_pole_factor ha0, i4_scale_affine_product_value hb hc
    (i4_scale_affine_pole_location ha ha0), i4ScaleSqAffineValue]

theorem i4_integral_scale_affine_dilog_value {z p a : ℝ} (hz : z ∈ Ioo 0 1)
    (hp : p ∈ Ioo 0 1) (ha : a < 1) (ha0 : a ≠ 0) :
    (∫ s in Ioo (0 : ℝ) 1, Li₂ (i4P2ScaleRatio z p s) / (1 - a * s)) =
      i4ScaleAffineDilogValue z p a := by
  rw [i4_integral_scale_pole_factor ha0,
    i4_scale_dilog_pole_value hz hp (Or.inr (i4_scale_affine_pole_location ha ha0)),
    i4ScaleAffineDilogValue]

/-- Divide a scale integrand by a positive affine factor. -/
theorem i4_scale_integrableOn_div {f : ℝ → ℝ} {a : ℝ} (ha : a < 1)
    (hf : IntegrableOn f (Ioo 0 1)) :
    IntegrableOn (fun s => f s / (1 - a * s)) (Ioo 0 1) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hf ⊢
  have h : ContinuousOn (fun s => (1 - a * s)⁻¹) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact i4_continuousOn_scale_inv ha
  simpa only [div_eq_mul_inv, mul_comm] using hf.continuousOn_mul h

/-- Partial fraction reduction for an arbitrary integrable numerator. -/
theorem i4_scale_integral_pair {f : ℝ → ℝ} {a b : ℝ} (ha : a < 1) (hb : b < 1)
    (hne : a ≠ b) (hf : IntegrableOn f (Ioo 0 1)) :
    (∫ s in Ioo (0 : ℝ) 1, f s / ((1 - a * s) * (1 - b * s))) =
      (a * (∫ s in Ioo (0 : ℝ) 1, f s / (1 - a * s)) -
        b * (∫ s in Ioo (0 : ℝ) 1, f s / (1 - b * s))) / (a - b) := by
  have h₁ := (i4_scale_integrableOn_div ha hf).const_mul a
  have h₂ := (i4_scale_integrableOn_div hb hf).const_mul b
  calc
    _ = ∫ s in Ioo (0 : ℝ) 1,
        (a * (f s / (1 - a * s)) - b * (f s / (1 - b * s))) / (a - b) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      have h := i4_scale_pair_partial_fraction ha hb (Ioo_subset_Icc_self hs) hne
      dsimp only
      simp only [div_eq_mul_inv] at h ⊢
      linear_combination f s * h
    _ = _ := by
      rw [integral_div, integral_sub h₁ h₂, integral_const_mul, integral_const_mul]

end QED.ThreeLoopE

end
