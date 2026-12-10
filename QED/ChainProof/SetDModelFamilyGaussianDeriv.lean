/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelFamilyGaussian
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Prod
import QED.ChainProof.SetDModelGaussianParameter
import QED.ChainProof.SetDModelGaussianPerturbation
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Derivatives of the family Gaussian moments

The exponent on the fixed Wick contour depends linearly on all nine parameters.
A derivative inserts a denominator polynomial with a minus sign.
-/

public section

open Complex Matrix MeasureTheory MvPolynomial Metric
open QED.Integration.LoopParam QED.Integration.LoopWick

namespace QED.ChainProof.SetDModel

private noncomputable def flatWickArg (x : Fin 3 × Fin 4 → ℝ) : Fin 3 × Fin 4 → ℂ :=
  sdModelWickLinear (fun j => (x j : ℂ))

/-- The integral of an insertion against the unnormalized fixed-contour Gaussian. -/
@[expose] noncomputable def sdModelFamilyGaussianMoment
    (P : MvPolynomial (Fin 3 × Fin 4) ℂ) (z : Fin 9 → ℝ) : ℂ :=
  ∫ x, eval (sdModelWickLinear (fun j => (x j : ℂ))) P * exp (-sdModelFamilyExponent z x)

private theorem flatWickArg_norm_le (x : Fin 3 × Fin 4 → ℝ) (j : Fin 3 × Fin 4) :
    ‖flatWickArg x j‖ ≤ max 1 ‖x‖ := by
  have hh := (norm_le_pi_norm x j).trans (le_max_right 1 _)
  by_cases hj : j.2 = 0 <;> simpa [flatWickArg, sdModelWickLinear, hj, norm_mul] using hh

private theorem continuous_flatWick_eval (P : MvPolynomial (Fin 3 × Fin 4) ℂ) :
    Continuous (fun x => eval (flatWickArg x) P) := by
  have hc (j : Fin 3 × Fin 4) : Continuous (fun x => flatWickArg x j) := by
    by_cases hj : j.2 = 0 <;>
      simp only [flatWickArg, sdModelWickLinear, hj, ite_true, ite_false]
    all_goals fun_prop
  simp only [eval_eq]
  fun_prop

private theorem totalDegree_familyAffine (i : Fin 9) (j : Fin 4) :
    (sdModelFamilyAffine i (fun s μ => X (s, μ) : Fin 3 → Fin 4 →
      MvPolynomial (Fin 3 × Fin 4) ℂ) j).totalDegree ≤ 1 := by
  have hcast (c : ℤ) : (c : MvPolynomial (Fin 3 × Fin 4) ℂ).totalDegree = 0 := by
    rw [← map_intCast (C : ℂ →+* MvPolynomial (Fin 3 × Fin 4) ℂ)]
    exact totalDegree_C _
  unfold sdModelFamilyAffine
  apply (totalDegree_add _ _).trans
  refine max_le ?_ ?_
  · apply totalDegree_finsetSum_le
    intro s _
    exact (totalDegree_mul _ _).trans (by rw [hcast, totalDegree_X, zero_add])
  · split
    · simpa only [hcast] using Nat.zero_le 1
    · simpa only [totalDegree_zero] using Nat.zero_le 1

private theorem totalDegree_familyDen (i : Fin 9) :
    (sdModelFamilyDenPolynomial i).totalDegree ≤ 2 := by
  let v (j : Fin 4) := sdModelFamilyAffine i (fun s μ => X (s, μ) : Fin 3 → Fin 4 →
    MvPolynomial (Fin 3 × Fin 4) ℂ) j
  change ((-(v 0 ^ 2)) + (∑ j : Fin 3, v j.succ ^ 2) +
      (sdModelFamilyMass i : MvPolynomial (Fin 3 × Fin 4) ℂ) ^ 2).totalDegree ≤ 2
  have h (j : Fin 4) : (v j ^ 2).totalDegree ≤ 2 :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (totalDegree_familyAffine i j))
  apply (totalDegree_add _ _).trans (max_le _ _)
  · apply (totalDegree_add _ _).trans (max_le _ _)
    · simpa only [totalDegree_neg] using h 0
    · exact totalDegree_finsetSum_le fun j _ => h j.succ
  · rw [← map_natCast (C : ℂ →+* MvPolynomial (Fin 3 × Fin 4) ℂ), ← map_pow, totalDegree_C]
    exact Nat.zero_le _

private theorem familyExponent_update (z : Fin 9 → ℝ) (i : Fin 9)
    (s : ℝ) (x : Fin 3 × Fin 4 → ℝ) :
    sdModelFamilyExponent (Function.update z i (z i + s)) x =
      sdModelFamilyExponent z x +
        (s : ℂ) * eval (flatWickArg x) (sdModelFamilyDenPolynomial i) := by
  simp only [sdModelFamilyExponent, flatWickArg]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self,
    ← Finset.sum_erase_add (f := fun j => (z j : ℂ) * _) _ (Finset.mem_univ i)]
  have he : (∑ j ∈ Finset.univ.erase i, ((Function.update z i (z i + s) j : ℝ) : ℂ) *
      eval (sdModelWickLinear (fun k => (x k : ℂ))) (sdModelFamilyDenPolynomial j)) =
      ∑ j ∈ Finset.univ.erase i, (z j : ℂ) *
        eval (sdModelWickLinear (fun k => (x k : ℂ))) (sdModelFamilyDenPolynomial j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [he, ofReal_add]
  ring

private theorem familyExponent_lower (z : Fin 9 → ℝ) (hz : ∑ i, z i ≠ 0)
    (hA : (symanzikMatrix sdModelFamilyAlpha z).PosDef) :
    ∃ B : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℝ, B.PosDef ∧ ∃ c : ℝ,
      ∀ x, x ⬝ᵥ B *ᵥ x - c ≤ (sdModelFamilyExponent z x).re := by
  let A := blockDiagonal (fun _ : Fin 4 => symanzikMatrix sdModelFamilyAlpha z)
  let b := sdModelFamilyFlatShift z
  let V := symanzikV sdModelFamilyAlpha sdModelFamilyOffset
    (fun i => (sdModelFamilyMass i : ℝ)) z
  have hB := posDef_blockDiagonal_loopWick (K := 4) hA
  refine ⟨_, sdModel_posDef_half hB, 2 * (b ⬝ᵥ A *ᵥ b) - V, fun x => ?_⟩
  have h := sdModel_gaussian_translate_lower hB x b (-I) (R := 1) (by simp)
  rw [sdModel_familyExponent_eq_shifted z hz hA.det_pos.ne', add_re, ofReal_re]
  simp only [one_pow, mul_one, neg_mul, ← sub_eq_add_neg] at h
  change _ ≤ (sdModelGaussianQuadratic A (fun j => (x j : ℂ) - I * (b j : ℂ))).re + V
  linarith only [h]

/-- Each polynomial insertion is integrable on the fixed contour throughout
the positive-definite parameter domain with nonzero parameter sum. -/
theorem sdModel_integrable_familyGaussian (z : Fin 9 → ℝ)
    (hz : ∑ i, z i ≠ 0) (hA : (symanzikMatrix sdModelFamilyAlpha z).PosDef)
    (P : MvPolynomial (Fin 3 × Fin 4) ℂ) :
    Integrable (fun x => eval (sdModelWickLinear (fun j => (x j : ℂ))) P *
      exp (-sdModelFamilyExponent z x)) := by
  obtain ⟨B, hB, c, hco⟩ := familyExponent_lower z hz hA
  have hm : Measurable (sdModelFamilyExponent z) := by
    change Measurable fun x => ∑ j, (z j : ℂ) * eval (flatWickArg x) (sdModelFamilyDenPolynomial j)
    exact (continuous_finsetSum _ (fun j _ => (continuous_flatWick_eval _).const_mul _)).measurable
  exact sdModel_integrable_mul_gaussian_of_growth hB P.totalDegree (by positivity) c
    (continuous_flatWick_eval P).measurable hm
    (fun x => norm_eval_le_loopWick P (le_max_left _ _) (flatWickArg_norm_le x)) hco

/-- All fixed-contour polynomial moments are measurable functions of the parameters. -/
theorem sdModel_measurable_familyGaussianMoment (P : MvPolynomial (Fin 3 × Fin 4) ℂ) :
    Measurable (sdModelFamilyGaussianMoment P) := by
  have h (i : Fin 9) : Continuous (fun q : (Fin 9 → ℝ) × (Fin 3 × Fin 4 → ℝ) =>
      (q.1 i : ℂ) * eval (flatWickArg q.2) (sdModelFamilyDenPolynomial i)) := by
    exact (continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)).mul
      ((continuous_flatWick_eval _).comp continuous_snd)
  have he : Continuous (fun q : (Fin 9 → ℝ) × (Fin 3 × Fin 4 → ℝ) =>
      sdModelFamilyExponent q.1 q.2) :=
    continuous_finsetSum _ fun i _ => h i
  have hh := ((continuous_flatWick_eval P).comp continuous_snd).mul
    (continuous_exp.comp he.neg)
  exact hh.stronglyMeasurable.integral_prod_right'.measurable

/-- Every Schwinger-coordinate derivative inserts the corresponding canonical denominator. -/
theorem sdModel_hasDerivAt_familyGaussianMoment (z : Fin 9 → ℝ)
    (hz : ∑ i, z i ≠ 0) (hA : (symanzikMatrix sdModelFamilyAlpha z).PosDef)
    (P : MvPolynomial (Fin 3 × Fin 4) ℂ) (i : Fin 9) :
    HasDerivAt (fun t => sdModelFamilyGaussianMoment P (Function.update z i t))
      (-sdModelFamilyGaussianMoment (P * sdModelFamilyDenPolynomial i) z) (z i) := by
  let D := sdModelFamilyDenPolynomial i
  let Q := sdModelFamilyExponent z
  let W := fun x => eval (flatWickArg x) D
  let d := max P.totalDegree (P * D).totalDegree
  let M := (∑ e ∈ P.support, ‖P.coeff e‖) + (∑ e ∈ (P * D).support, ‖(P * D).coeff e‖)
  let K := ∑ e ∈ D.support, ‖D.coeff e‖
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hp (x : Fin 3 × Fin 4 → ℝ) : ‖eval (flatWickArg x) P‖ ≤ M * (max 1 ‖x‖) ^ d := by
    refine (norm_eval_le_loopWick P (le_max_left _ _) (flatWickArg_norm_le x)).trans ?_
    apply mul_le_mul
    · exact le_add_of_nonneg_right (by positivity)
    · exact pow_le_pow_right₀ (le_max_left _ _) (le_max_left _ _)
    · positivity
    · positivity
  have hpd (x : Fin 3 × Fin 4 → ℝ) :
      ‖eval (flatWickArg x) P * W x‖ ≤ M * (max 1 ‖x‖) ^ d := by
    rw [show W x = eval (flatWickArg x) D from rfl, ← map_mul]
    refine (norm_eval_le_loopWick (P * D) (le_max_left _ _) (flatWickArg_norm_le x)).trans ?_
    apply mul_le_mul
    · exact le_add_of_nonneg_left (by positivity)
    · exact pow_le_pow_right₀ (le_max_left _ _) (le_max_right _ _)
    · positivity
    · positivity
  have hd (x : Fin 3 × Fin 4 → ℝ) : ‖W x‖ ≤ K * (max 1 ‖x‖) ^ 2 :=
    (norm_eval_le_loopWick D (le_max_left _ _) (flatWickArg_norm_le x)).trans <|
      mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (le_max_left _ _) (totalDegree_familyDen i)) hK
  obtain ⟨A, hA', C₀, hQ⟩ := familyExponent_lower z hz hA
  obtain ⟨B, hB, c, hc, hlow⟩ := sdModel_gaussian_perturbation_lower hA' Q W C₀ hQ hK hd
  have hmQ : Measurable Q := by
    change Measurable fun x => ∑ j, (z j : ℂ) * eval (flatWickArg x) (sdModelFamilyDenPolynomial j)
    exact (continuous_finsetSum _ (fun j _ => (continuous_flatWick_eval _).const_mul _)).measurable
  have hder := sdModel_hasDerivAt_gaussianParameter hB d hM (C₀ + 1)
    (fun x => eval (flatWickArg x) P) Q W (continuous_flatWick_eval P).measurable hmQ
    (continuous_flatWick_eval D).measurable hp hpd (ball_mem_nhds (0 : ℝ) hc)
    (fun s hs => hlow s (by simpa [Real.dist_eq] using hs))
  have hsub : HasDerivAt (fun t : ℝ => t - z i) 1 (z i) := (hasDerivAt_id _).sub_const _
  have hpoint : (fun t : ℝ => t - z i) (z i) = 0 := sub_self _
  rw [← hpoint] at hder
  have hcomp := hder.scomp (h := fun t : ℝ => t - z i) (z i) hsub
  simp only [sub_self, one_smul, ofReal_zero, zero_mul, add_zero, neg_mul,
    integral_neg] at hcomp
  convert hcomp using 1
  · funext t
    have ht : z i + (t - z i) = t := by ring
    have he := familyExponent_update z i (t - z i)
    simp only [ht] at he
    simp only [Function.comp_apply, sdModelFamilyGaussianMoment, Q, W, D, he, flatWickArg]
  · simp only [sdModelFamilyGaussianMoment, Q, flatWickArg, W, D, map_mul]

end QED.ChainProof.SetDModel
