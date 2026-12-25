/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblEuclidParts
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# A massless line next to a slowly varying integrand

In four dimensions `1 / k²` is integrable near the origin. An integrand which changes by at most a
constant factor when `k` moves by a vector of length one therefore stays integrable after
multiplication by `1 + 1 / k²`.
-/

public section

open MeasureTheory Set Metric

namespace QED.TotalProof.Lbl

theorem sqE_nonneg (k : Fin 4 → ℝ) : 0 ≤ sqE k := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem norm_sq_le_sqE (k : Fin 4 → ℝ) : ‖k‖ ^ 2 ≤ sqE k := by
  have h : ‖k‖ ≤ √(sqE k) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun μ => by
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun μ => k μ ^ 2)
      (fun j _ => sq_nonneg (k j)) (Finset.mem_univ μ))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt (sqE_nonneg k))

theorem continuous_sqE : Continuous sqE := by unfold sqE; fun_prop

theorem measurable_sqE : Measurable sqE := continuous_sqE.measurable

private theorem integrableOn_inv_sqE :
    IntegrableOn (fun k : Fin 4 → ℝ => (sqE k)⁻¹) (ball 0 1) := by
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2) (by simp) (by simp; norm_num)
    (Filter.Eventually.of_forall fun k => ?_) measurable_sqE.inv.aestronglyMeasurable
  rw [one_mul, norm_inv, Real.norm_of_nonneg (sqE_nonneg k), Real.rpow_neg (norm_nonneg k),
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rcases eq_or_ne k 0 with rfl | hk
  · simp [sqE]
  · exact inv_anti₀ (pow_pos (norm_pos_iff.mpr hk) 2) (norm_sq_le_sqE k)

/-- Part 1 of the Euclidean form: a massless line next to a slowly varying integrand. -/
theorem partSoft : PartSoft := by
  intro F _ ν _ G C hG h0 hC hI
  have hball : (0 : ENNReal) < volume (ball (0 : Fin 4 → ℝ) 1) := measure_ball_pos _ _ one_pos
  have hz : Measurable fun z => G (0, z) := hG.comp (measurable_const.prodMk measurable_id)
  have hslice : Integrable (fun z => G (0, z)) ν := by
    have hae : ∀ᵐ k : Fin 4 → ℝ, Integrable (fun z => G (k, z)) ν := hI.prod_right_ae
    obtain ⟨k, hk, hi⟩ : ∃ k ∈ ball (0 : Fin 4 → ℝ) 1, Integrable (fun z => G (k, z)) ν := by
      by_contra! h
      exact hball.ne' (measure_mono_null (fun k hk => h k hk) hae)
    refine (hi.const_mul C).mono' hz.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    have h := hC k (-k) z (by rw [norm_neg]; exact (mem_ball_zero_iff.mp hk).le)
    rwa [Real.norm_of_nonneg (h0 _), ← add_neg_cancel k]
  have hnear : Integrable (fun q : (Fin 4 → ℝ) × F =>
      C * ((ball (0 : Fin 4 → ℝ) 1).indicator (fun k => (sqE k)⁻¹) q.1 * G (0, q.2)))
      (volume.prod ν) :=
    ((integrableOn_inv_sqE.integrable_indicator measurableSet_ball).mul_prod hslice).const_mul C
  have hm : Measurable (fun q : (Fin 4 → ℝ) × F => G q * (sqE q.1)⁻¹) :=
    hG.mul (measurable_sqE.comp measurable_fst).inv
  have h2 : Integrable (fun q : (Fin 4 → ℝ) × F => G q * (sqE q.1)⁻¹) (volume.prod ν) := by
    refine (hI.add hnear).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
    have hs := inv_nonneg.mpr (sqE_nonneg q.1)
    rw [Real.norm_of_nonneg (mul_nonneg (h0 q) hs), Pi.add_apply]
    by_cases hq : q.1 ∈ ball (0 : Fin 4 → ℝ) 1
    · rw [indicator_of_mem hq]
      have h := hC 0 q.1 q.2 (mem_ball_zero_iff.mp hq).le
      rw [zero_add] at h
      calc G q * (sqE q.1)⁻¹ ≤ C * G (0, q.2) * (sqE q.1)⁻¹ := mul_le_mul_of_nonneg_right h hs
        _ = C * ((sqE q.1)⁻¹ * G (0, q.2)) := by ring
        _ ≤ _ := le_add_of_nonneg_left (h0 q)
    · rw [indicator_of_notMem hq, zero_mul, mul_zero, add_zero]
      have h1 : 1 ≤ ‖q.1‖ := not_lt.mp fun h => hq (mem_ball_zero_iff.mpr h)
      have h2 : 1 ≤ sqE q.1 := (one_le_pow₀ h1).trans (norm_sq_le_sqE _)
      exact mul_le_of_le_one_right (h0 q) (inv_le_one_of_one_le₀ h2)
  simp only [mul_add, mul_one]
  exact hI.add h2

end QED.TotalProof.Lbl

end
