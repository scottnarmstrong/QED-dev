/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1ScaleMixed

/-!
# Set (e), master I₄: rational scale factors and the double pole

Partial fractions separate the two affine scale factors. For the double pole,
integration by parts lowers the pole order, with the remaining term
`log (1 - b * s) / s` evaluated by the defining dilogarithm integral.
-/

@[expose] public section

open MeasureTheory Set Real
open QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

/-- Two affine scale factors integrated over the unit interval. -/
noncomputable def i4ScalePairValue (a b : ℝ) : ℝ :=
  if a = b then (1 - a)⁻¹ else (a * i4ScaleInvValue a - b * i4ScaleInvValue b) / (a - b)

theorem i4_continuousOn_scale_pair {a b : ℝ} (ha : a < 1) (hb : b < 1) :
    ContinuousOn (fun s => 1 / ((1 - a * s) * (1 - b * s))) (Icc 0 1) := by
  refine continuousOn_const.div (by fun_prop) fun _ hs => ?_
  exact mul_ne_zero (i4_scale_affine_pos ha hs).ne' (i4_scale_affine_pos hb hs).ne'

private theorem i4_integral_scale_pair_diag {a : ℝ} (ha : a < 1) :
    (∫ s in Ioo (0 : ℝ) 1, 1 / ((1 - a * s) * (1 - a * s))) = (1 - a)⁻¹ := by
  have hd : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => s / (1 - a * s)) (1 / ((1 - a * s) * (1 - a * s))) s := by
    intro s hs
    have hX := i4_scale_affine_pos ha hs
    have h := (hasDerivAt_id' s).div
      (((hasDerivAt_id' s).const_mul a).const_sub 1) hX.ne'
    refine h.congr_deriv ?_
    simp only [mul_one]
    field_simp [hX.ne']
    ring
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => hd s (Ioo_subset_Icc_self hs))
      ((i4_continuousOn_scale_pair ha ha).intervalIntegrable_of_Icc zero_le_one)]
  simp

private theorem i4_scale_pair_pf_aux {a b X Y : ℝ} (hX : X ≠ 0) (hY : Y ≠ 0)
    (h : a - b ≠ 0) (he : a * Y - b * X = a - b) :
    1 / (X * Y) = (a * X⁻¹ - b * Y⁻¹) / (a - b) := by
  field_simp
  linear_combination -he

theorem i4_scale_pair_partial_fraction {a b s : ℝ} (ha : a < 1) (hb : b < 1)
    (hs : s ∈ Icc 0 1) (hab : a ≠ b) :
    1 / ((1 - a * s) * (1 - b * s)) =
      (a * (1 - a * s)⁻¹ - b * (1 - b * s)⁻¹) / (a - b) := by
  exact i4_scale_pair_pf_aux (i4_scale_affine_pos ha hs).ne'
    (i4_scale_affine_pos hb hs).ne' (sub_ne_zero.mpr hab) (by ring)

theorem i4_scale_pair_value {a b : ℝ} (ha : a < 1) (hb : b < 1) :
    (∫ s in Ioo (0 : ℝ) 1, 1 / ((1 - a * s) * (1 - b * s))) = i4ScalePairValue a b := by
  by_cases hab : a = b
  · subst b
    simpa [i4ScalePairValue] using i4_integral_scale_pair_diag ha
  have h₁ := ((i4_continuousOn_scale_inv ha).integrableOn_compact
    (μ := volume) isCompact_Icc).mono_set Ioo_subset_Icc_self
  have h₂ := ((i4_continuousOn_scale_inv hb).integrableOn_compact
    (μ := volume) isCompact_Icc).mono_set Ioo_subset_Icc_self
  calc
    _ = ∫ s in Ioo (0 : ℝ) 1, (a * (1 - a * s)⁻¹ - b * (1 - b * s)⁻¹) / (a - b) :=
      setIntegral_congr_fun measurableSet_Ioo
        (fun s hs => i4_scale_pair_partial_fraction ha hb (Ioo_subset_Icc_self hs) hab)
    _ = _ := by
      rw [integral_div,
        integral_sub (h₁.const_mul a) (h₂.const_mul b), integral_const_mul, integral_const_mul,
        i4_scale_inv_value ha, i4_scale_inv_value hb, i4ScalePairValue, ite_eq_right hab]

/-- The subtracted logarithm at the endpoint (s=0) is integrable. -/
theorem i4_scale_log_div_value {b : ℝ} (hb : b < 1) :
    IntegrableOn (fun s => log (1 - b * s) / s) (Ioo 0 1) ∧
      ∫ s in Ioo (0 : ℝ) 1, log (1 - b * s) / s = -dilogI b := by
  let g (s : ℝ) := b * dilogKer (b * s)
  have he : ∀ s ∈ Ioo (0 : ℝ) 1, g s = log (1 - b * s) / s := by
    intro s hs
    by_cases h : b = 0
    · simp [g, h]
    unfold g dilogKer
    rw [ite_eq_right (mul_ne_zero h hs.1.ne')]
    field_simp
  have hc : ContinuousOn g (Icc 0 1) :=
    (continuousOn_dilogKer.comp (by fun_prop)
      fun s hs => i4_scale_mul_lt_one hb hs).const_mul b
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => -dilogI (b * s)) (g s) s := by
    intro s hs
    have h := ((hasDerivAt_dilogI (i4_scale_mul_lt_one hb hs)).comp s
      ((hasDerivAt_id' s).const_mul b)).neg
    refine h.congr_deriv ?_
    simp [g, mul_comm]
  refine ⟨((hc.integrableOn_compact (μ := volume) isCompact_Icc).mono_set
    Ioo_subset_Icc_self).congr_fun he measurableSet_Ioo, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioo he, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => hd s (Ioo_subset_Icc_self hs))
      (hc.intervalIntegrable_of_Icc zero_le_one)]
  simp

/-- The logarithmic scale integral with a double affine pole. -/
noncomputable def i4ScalePoleValue (a b : ℝ) : ℝ :=
  -dilogI b + a * i4ScaleMixedValue a b + log (1 - b) / (1 - a) + b * i4ScalePairValue a b

private theorem i4_scale_pole_primitive {a b s : ℝ} (ha : a < 1) (hb : b < 1)
    (hs : s ∈ Icc 0 1) :
    HasDerivAt (fun s => log (1 - b * s) / (1 - a * s))
      (a * (log (1 - b * s) / (1 - a * s) ^ 2) -
        b * (1 / ((1 - a * s) * (1 - b * s)))) s := by
  have hX := i4_scale_affine_pos ha hs
  have hY := i4_scale_affine_pos hb hs
  have h := (i4_hasDerivAt_scale_log hY).div
    (((hasDerivAt_id' s).const_mul a).const_sub 1) hX.ne'
  refine h.congr_deriv ?_
  simp only [mul_one]
  field_simp [hX.ne', hY.ne']
  ring

private theorem i4_scale_pole_ibp {a b : ℝ} (ha : a < 1) (hb : b < 1) :
    a * (∫ s in Ioo (0 : ℝ) 1, log (1 - b * s) / (1 - a * s) ^ 2) =
      log (1 - b) / (1 - a) + b * i4ScalePairValue a b := by
  have hc₁ : ContinuousOn (fun s => a * (log (1 - b * s) / (1 - a * s) ^ 2)) (Icc 0 1) :=
    ((i4_continuousOn_scale_log hb).div (by fun_prop)
      (fun s hs => pow_ne_zero 2 (i4_scale_affine_pos ha hs).ne')).const_mul a
  have hc₂ := (i4_continuousOn_scale_pair ha hb).const_mul b
  have hi₁ := (hc₁.integrableOn_compact (μ := volume) isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hi₂ := (hc₂.integrableOn_compact (μ := volume) isCompact_Icc).mono_set Ioo_subset_Icc_self
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (fun s hs => (i4_scale_pole_primitive ha hb hs).continuousAt.continuousWithinAt)
    (fun s hs => i4_scale_pole_primitive ha hb (Ioo_subset_Icc_self hs))
    ((hc₁.sub hc₂).intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_sub hi₁ hi₂, integral_const_mul, integral_const_mul, i4_scale_pair_value ha hb] at he
  simp only [mul_one, mul_zero, sub_zero, log_one, zero_div] at he
  linarith only [he]

private theorem i4_scale_pole_pf_aux {X a s L : ℝ} (hX : X ≠ 0) (hs : s ≠ 0)
    (he : X ^ 2 + s * a * X + s * a = 1) :
    L / (s * X ^ 2) = L / s + a * (L / X) + a * (L / X ^ 2) := by
  field_simp
  linear_combination -L * he

theorem i4_scale_pole_value {a b : ℝ} (ha : a < 1) (hb : b < 1) :
    (∫ s in Ioo (0 : ℝ) 1, log (1 - b * s) / (s * (1 - a * s) ^ 2)) =
      i4ScalePoleValue a b := by
  have hl := i4_scale_log_div_value hb
  have hY := i4_continuousOn_scale_log hb
  have h₁ : IntegrableOn (fun s => a * (log (1 - b * s) / (1 - a * s))) (Icc 0 1) :=
    ((hY.div (by fun_prop) (fun s hs => (i4_scale_affine_pos ha hs).ne')
    ).const_mul a).integrableOn_compact (μ := volume) isCompact_Icc
  have h₂ : IntegrableOn (fun s => a * (log (1 - b * s) / (1 - a * s) ^ 2)) (Icc 0 1) :=
    ((hY.div (by fun_prop) (fun s hs => pow_ne_zero 2 (i4_scale_affine_pos ha hs).ne')
    ).const_mul a).integrableOn_compact (μ := volume) isCompact_Icc
  calc
    _ = ∫ s in Ioo (0 : ℝ) 1, log (1 - b * s) / s + a * (log (1 - b * s) / (1 - a * s)) +
          a * (log (1 - b * s) / (1 - a * s) ^ 2) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      dsimp only
      exact i4_scale_pole_pf_aux (i4_scale_affine_pos ha (Ioo_subset_Icc_self hs)).ne'
        hs.1.ne' (by ring)
    _ = _ := by
      let f₁ (s : ℝ) := log (1 - b * s) / s
      let f₂ (s : ℝ) := a * (log (1 - b * s) / (1 - a * s))
      let f₃ (s : ℝ) := a * (log (1 - b * s) / (1 - a * s) ^ 2)
      have hi₁ : IntegrableOn f₁ (Ioo 0 1) := hl.1
      have hi₂ : IntegrableOn f₂ (Ioo 0 1) := h₁.mono_set Ioo_subset_Icc_self
      have hi₃ : IntegrableOn f₃ (Ioo 0 1) := h₂.mono_set Ioo_subset_Icc_self
      have he : (∫ s in Ioo (0 : ℝ) 1, (f₁ + f₂) s + f₃ s) =
          (∫ s in Ioo (0 : ℝ) 1, f₁ s) + (∫ s in Ioo (0 : ℝ) 1, f₂ s) +
            (∫ s in Ioo (0 : ℝ) 1, f₃ s) :=
        (integral_add (hi₁.add hi₂) hi₃).trans
          (congrArg (· + (∫ s in Ioo (0 : ℝ) 1, f₃ s)) (integral_add hi₁ hi₂))
      change (∫ s in Ioo (0 : ℝ) 1, (f₁ + f₂) s + f₃ s) = _
      rw [he]
      dsimp only [f₁, f₂, f₃]
      rw [
        integral_const_mul, integral_const_mul, hl.2, i4_scale_mixed_value ha hb,
        i4_scale_pole_ibp ha hb, i4ScalePoleValue]
      ring

end QED.ThreeLoopE

end
