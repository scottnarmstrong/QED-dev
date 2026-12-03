/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The scalar Laplace step of the set (d) model comparison

The factorial in the Feynman simplex value cancels the integer Gamma
normalization. A positive completed-square denominator provides the
absolute-integrability equivalence required for switching the loop and
radial integrations, with a complex numerator.
-/

public section

open MeasureTheory Set Complex

namespace QED.ChainProof.SetDModel

private theorem integrable_radial_pow_exp (n : ℕ) {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-(d * t))) (Ioi 0) := by
  simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := n) (b := d)
      (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)) one_pos hd)

private theorem integral_radial_pow_exp (n : ℕ) {d : ℝ} (hd : 0 < d) :
    (∫ t in Ioi (0 : ℝ), t ^ n * Real.exp (-(d * t))) = (n.factorial : ℝ) * (d ^ (n + 1))⁻¹ := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (n : ℝ) + 1) (by positivity) hd
  have hh : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := Nat.cast_succ n |>.symm
  have hs : ((n + 1 : ℕ) : ℝ) - 1 = n := by rw [Nat.cast_succ, add_sub_cancel_right]
  have hg : Real.Gamma (((n + 1 : ℕ) : ℝ)) = n.factorial := by
    rw [Nat.cast_succ, Real.Gamma_nat_eq_factorial]
  simp only [hh, hs, Real.rpow_natCast, hg, one_div, inv_pow] at h
  simpa only [mul_comm] using h

/-- Laplace substitution through an arbitrary absolutely integrable complex momentum density. -/
theorem sdModel_integral_laplace_moment {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [SFinite μ] (n : ℕ) (D : E → ℝ) (P : E → ℂ)
    (hD : ∀ᵐ y ∂μ, 0 < D y) (hd : Measurable D) (hp : Measurable P)
    (hI : Integrable (fun y => P y * ((D y : ℂ) ^ (n + 1))⁻¹) μ) :
    Integrable (fun q : E × ℝ => P q.1 * ((q.2 ^ n * Real.exp (-(D q.1 * q.2)) : ℝ) : ℂ))
        (μ.prod (volume.restrict (Ioi 0))) ∧
      (n.factorial : ℂ) * (∫ y, P y * ((D y : ℂ) ^ (n + 1))⁻¹ ∂μ) =
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ n * ∫ y, P y * exp (-(D y * t : ℝ)) ∂μ := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let r (y : E) (t : ℝ) := t ^ n * Real.exp (-(D y * t))
  let F (q : E × ℝ) := P q.1 * (r q.1 q.2 : ℂ)
  have hr : Measurable (fun q : E × ℝ => r q.1 q.2) :=
    (measurable_snd.pow_const _).mul
      (Real.continuous_exp.measurable.comp (((hd.comp measurable_fst).mul measurable_snd).neg))
  have hF : Measurable F := (hp.comp measurable_fst).mul (continuous_ofReal.measurable.comp hr)
  have hInt : Integrable F (μ.prod ν) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [hD] with y hy
      exact ((integrable_radial_pow_exp n hy).ofReal).const_mul (P y)
    · apply (hI.norm.const_mul (n.factorial : ℝ)).congr
      filter_upwards [hD] with y hy
      have hnorm :
          (∫ t, ‖F (y, t)‖ ∂ν) = ∫ t, ‖P y‖ * r y t ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
        rw [show F (y,t) = P y * (r y t : ℂ) from rfl, norm_mul, norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (pow_nonneg ht.le _) (Real.exp_pos _).le)]
      rw [hnorm, integral_const_mul, integral_radial_pow_exp n hy, norm_mul, norm_inv, norm_pow,
        norm_real, Real.norm_eq_abs, abs_of_nonneg hy.le]
      ring
  refine ⟨hInt, ?_⟩
  have hinner : ∀ᵐ y ∂μ,
      (∫ t, F (y, t) ∂ν) = (n.factorial : ℂ) * (P y * ((D y : ℂ) ^ (n + 1))⁻¹) := by
    filter_upwards [hD] with y hy
    change (∫ t, P y * (r y t : ℂ) ∂ν) = _
    rw [integral_const_mul, integral_complex_ofReal, integral_radial_pow_exp n hy]
    push_cast
    ring
  calc
    _ = ∫ y, ∫ t, F (y, t) ∂ν ∂μ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hinner] with y hy using hy.symm
    _ = ∫ q, F q ∂μ.prod ν := (integral_prod F hInt).symm
    _ = ∫ t, ∫ y, F (y, t) ∂μ ∂ν := integral_prod_symm F hInt
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with t
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [F, r, ofReal_mul, ofReal_pow, ofReal_exp, ofReal_neg]
      ring

end QED.ChainProof.SetDModel
