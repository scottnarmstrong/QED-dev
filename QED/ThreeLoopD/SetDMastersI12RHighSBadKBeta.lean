/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadKMoments
import QED.ThreeLoopD.SetDMastersI12RHighPt
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Set (d), master I₁₂: exact beta factors for the quadratic base

Squaring the angular coordinate supplies the half-integer beta factor
and its adjacent-weight recurrence.
-/

public section

open Set MeasureTheory Complex

namespace QED.ThreeLoopD

theorem integral_i12HSBadKWeight {b : ℂ} (hb : -1 < b.re) :
    (∫ σ in Ioo (0 : ℝ) 1, i12HSBadKWeight b σ) = i12HSBeta (1 / 2) (b + 1) / 2 := by
  let f : ℝ → ℝ := fun σ => σ ^ 2
  let F : ℝ → ℂ := fun t => (t : ℂ) ^ (-(1 / 2) : ℂ) * ((1 - t : ℝ) : ℂ) ^ b
  have hf : Continuous f := by unfold f; fun_prop
  have hmono : StrictMonoOn f (Icc 0 1) := by
    intro x hx y _ hxy
    exact pow_lt_pow_left₀ hxy hx.1 (by norm_num)
  have he : f '' Ioo 0 1 = Ioo 0 1 := by
    rw [hf.continuousOn.image_Ioo_of_strictMonoOn zero_le_one hmono]
    simp [f]
  have hd : ∀ σ ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt f (2 * σ) (Ioo 0 1) σ := by
    intro σ _
    have h := hasDerivAt_pow 2 σ
    simpa [f] using h.hasDerivWithinAt (s := Ioo 0 1)
  have hcv : EqOn (fun σ => |2 * σ| • F (f σ)) (fun σ => 2 * i12HSBadKWeight b σ)
      (Ioo 0 1) := by
    intro σ hσ
    dsimp [F, f, i12HSBadKWeight, i12HSBadKUnit]
    rw [abs_of_pos (mul_pos (by norm_num) hσ.1), ofReal_mul, ofReal_ofNat]
    have hP : ((σ ^ 2 : ℝ) : ℂ) ^ (-(1 / 2) : ℂ) = (σ : ℂ)⁻¹ := by
      rw [i12_cpow_lin (sq_pos_of_pos hσ.1), ← cpow_one (σ : ℂ), ← cpow_neg, i12_cpow_lin hσ.1,
        Real.log_pow]
      push_cast
      congr 1
      ring
    rw [hP, ← mul_assoc, mul_assoc (2 : ℂ) (σ : ℂ),
      mul_inv_cancel₀ (ofReal_ne_zero.mpr hσ.1.ne'), mul_one]
  have hI : (∫ t in Ioo (0 : ℝ) 1, F t) = i12HSBeta (1 / 2) (b + 1) := by
    have H := (i12HS_beta_sub_one (p := 1 / 2) (q := b + 1) (by norm_num)
      (by simp; linarith)).2
    simpa only [F, show (1 / 2 : ℂ) - 1 = -(1 / 2) by norm_num, add_sub_cancel_right] using H
  have H : (∫ t in Ioo (0 : ℝ) 1, F t) =
      2 * (∫ σ in Ioo (0 : ℝ) 1, i12HSBadKWeight b σ) := by
    conv_lhs => rw [← he]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd
      (hmono.mono Ioo_subset_Icc_self).injOn, setIntegral_congr_fun measurableSet_Ioo hcv,
      integral_const_mul]
  rw [hI] at H
  linear_combination -H / 2

theorem i12HSBadKWeight_recurrence {u : ℂ} (hu : 0 < u.re) :
    2 * u * (∫ σ in Ioo (0 : ℝ) 1, i12HSBadKWeight (u - 1) σ) =
      (2 * u + 1) * (∫ σ in Ioo (0 : ℝ) 1, i12HSBadKWeight u σ) := by
  have hun : u ≠ 0 := fun h => by rw [h, zero_re] at hu; exact (lt_irrefl _ hu)
  have h1 : 0 < ((1 / 2 : ℂ) + u).re := by simp; linarith
  have h1n : (1 / 2 : ℂ) + u ≠ 0 := fun h => by rw [h, zero_re] at h1; exact (lt_irrefl _ h1)
  have hG := Gamma_ne_zero_of_re_pos h1
  rw [integral_i12HSBadKWeight (by simp; linarith : -1 < (u - 1).re),
    integral_i12HSBadKWeight (by linarith : -1 < u.re), sub_add_cancel]
  unfold i12HSBeta
  rw [Gamma_add_one _ hun, show (1 / 2 : ℂ) + (u + 1) = (1 / 2 + u) + 1 by ring,
    Gamma_add_one _ h1n]
  rw [show 2 * u + 1 = 2 * (1 / 2 + u) by ring]
  generalize (1 / 2 : ℂ) + u = v at h1n hG ⊢
  field_simp

/-- The factor left by multiplying the base beta moment by the regulator. -/
@[expose] noncomputable def i12HSBadKBaseNormalized (ε : ℂ) : ℂ :=
  Gamma (1 / 2) * Gamma (1 + 2 * ε) / (4 * Gamma (1 / 2 + 2 * ε))

theorem i12HSBadKBase_eq_normalized {ε : ℂ} (h0 : 0 < ε.re) :
    ε * i12HSBadKBase ε = i12HSBadKBaseNormalized ε := by
  have hε : ε ≠ 0 := fun h => by rw [h, zero_re] at h0; exact (lt_irrefl _ h0)
  have h2 : (2 * ε) ≠ 0 := mul_ne_zero (by norm_num) hε
  have hg : Gamma (1 / 2 + 2 * ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  unfold i12HSBadKBase i12HSBadKBaseNormalized
  rw [integral_i12HSBadKWeight (by simp; linarith), sub_add_cancel, i12HSBeta,
    show 1 + 2 * ε = 2 * ε + 1 by ring, Gamma_add_one _ h2]
  field_simp

  ring
end QED.ThreeLoopD
