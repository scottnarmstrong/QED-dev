/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelGaussianBound
import QED.ChainProof.SetDModelGaussianHolomorphic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Translation of polynomial Gaussians

Translation in a complex direction of the form `u • b` preserves the
integral, for real `b` and complex `u`.
-/

public section

open Complex Matrix MeasureTheory MvPolynomial Metric
open QED.Integration.LoopWick

namespace QED.ChainProof.SetDModel

/-- The complex extension of a real quadratic form. -/
@[expose] noncomputable def sdModelGaussianQuadratic {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (y : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, (A i j : ℂ) * y i * y j

private theorem re_gaussianQuadratic {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (y : ι → ℂ) :
    (sdModelGaussianQuadratic A y).re =
      (fun i => (y i).re) ⬝ᵥ A *ᵥ (fun i => (y i).re) -
        (fun i => (y i).im) ⬝ᵥ A *ᵥ (fun i => (y i).im) := by
  simp only [sdModelGaussianQuadratic, re_sum, mul_re, mul_im, ofReal_re, ofReal_im,
    zero_mul, sub_zero, add_zero, dotProduct, mulVec,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

private theorem quadratic_translate_lower {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (x a : ι → ℝ) :
    (x ⬝ᵥ A *ᵥ x) / 2 - (a ⬝ᵥ A *ᵥ a) ≤ (x + a) ⬝ᵥ A *ᵥ (x + a) := by
  have hp := hA.posSemidef.dotProduct_mulVec_nonneg (x + 2 • a : ι → ℝ)
  simp only [star_trivial] at hp
  have he : (x + 2 • a : ι → ℝ) ⬝ᵥ A *ᵥ (x + 2 • a) =
      2 * ((x + a) ⬝ᵥ A *ᵥ (x + a)) - (x ⬝ᵥ A *ᵥ x) + 2 * (a ⬝ᵥ A *ᵥ a) := by
    simp only [dotProduct, mulVec, two_nsmul, Pi.add_apply, Finset.mul_sum]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  linarith only [he, hp]

private theorem quadratic_smul_real {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    (c • x) ⬝ᵥ A *ᵥ (c • x) = c ^ 2 * (x ⬝ᵥ A *ᵥ x) := by
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

/-- The real part of any bounded Gaussian translation controls a fixed half-form. -/
theorem sdModel_gaussian_translate_lower {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (x b : ι → ℝ)
    {R : ℝ} (u : ℂ) (hu : ‖u‖ ≤ R) :
    x ⬝ᵥ ((1 / 2 : ℝ) • A) *ᵥ x - 2 * R ^ 2 * (b ⬝ᵥ A *ᵥ b) ≤
      (sdModelGaussianQuadratic A (fun i => (x i : ℂ) + u * (b i : ℂ))).re := by
  have hea : (fun i => ((x i : ℂ) + u * (b i : ℂ)).re) = x + u.re • b := by
    ext i
    simp only [add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hei : (fun i => ((x i : ℂ) + u * (b i : ℂ)).im) = u.im • b := by
    ext i
    simp only [add_im, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add,
      Pi.smul_apply, smul_eq_mul]
  rw [re_gaussianQuadratic, hea, hei, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h := quadratic_translate_lower hA x (u.re • b)
  rw [quadratic_smul_real] at h ⊢
  have hb : 0 ≤ b ⬝ᵥ A *ᵥ b := by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg b
  have hRr := sq_le_sq' (neg_le_of_abs_le ((abs_re_le_norm u).trans hu))
    (le_of_abs_le ((abs_re_le_norm u).trans hu))
  have hRi := sq_le_sq' (neg_le_of_abs_le ((abs_im_le_norm u).trans hu))
    (le_of_abs_le ((abs_im_le_norm u).trans hu))
  linarith only [h, mul_le_mul_of_nonneg_right hRr hb,
    mul_le_mul_of_nonneg_right hRi hb]

/-- A polynomial Gaussian on a real positive definite form is unchanged by
complex translation along a fixed real vector. -/
theorem sdModel_integral_gaussian_translate {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (P : MvPolynomial ι ℂ)
    (b : ι → ℝ) (u : ℂ) :
    (∫ x : ι → ℝ, eval (fun i => (x i : ℂ) + u * (b i : ℂ)) P *
      exp (-sdModelGaussianQuadratic A (fun i => (x i : ℂ) + u * (b i : ℂ)))) =
      ∫ x : ι → ℝ, eval (fun i => (x i : ℂ)) P *
        exp (-sdModelGaussianQuadratic A (fun i => (x i : ℂ))) := by
  let y (w : ℂ) (x : ι → ℝ) (i : ι) := (x i : ℂ) + w * (b i : ℂ)
  let F (w : ℂ) (x : ι → ℝ) := eval (y w x) P * exp (-sdModelGaussianQuadratic A (y w x))
  have hF : Continuous (fun q : (ι → ℝ) × ℂ => F q.2 q.1) := by
    simp only [F, sdModelGaussianQuadratic, y, eval_eq]
    fun_prop
  have hd (x : ι → ℝ) : Differentiable ℂ (fun w => F w x) := by
    simp only [F, sdModelGaussianQuadratic, y, eval_eq]
    fun_prop
  have hbound (w : ℂ) : ∃ B : (ι → ℝ) → ℝ, Integrable B ∧
      ∀ z ∈ closedBall w (2 * 1), ∀ x, ‖F z x‖ ≤ B x := by
    let R := ‖w‖ + 2
    let D := 1 + R * ‖b‖
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hD : 1 ≤ D := le_add_of_nonneg_right (mul_nonneg hR (norm_nonneg _))
    let M := (∑ e ∈ P.support, ‖P.coeff e‖) * D ^ P.totalDegree
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hhalf : ((1 / 2 : ℝ) • A).PosDef := by
      refine PosDef.of_dotProduct_mulVec_pos (hA.1.smul (by simp [IsSelfAdjoint])) ?_
      intro x hx
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_pos (by norm_num) (hA.dotProduct_mulVec_pos hx)
    obtain ⟨B, hB, hmajor⟩ := sdModel_gaussian_growth_majorant hhalf P.totalDegree hM
      (2 * R ^ 2 * (b ⬝ᵥ A *ᵥ b))
    refine ⟨B, hB, fun z hz x => ?_⟩
    have hzR : ‖z‖ ≤ R := by
      have hh := dist_triangle z w (0 : ℂ)
      rw [dist_zero_right, dist_zero_right] at hh
      have hb := mem_closedBall.mp hz
      dsimp [R]
      linarith
    have hρ : 1 ≤ D * max 1 ‖x‖ := by
      calc
        1 = 1 * 1 := by ring
        _ ≤ _ := mul_le_mul hD (le_max_left _ _) zero_le_one (zero_le_one.trans hD)
    have hy (i : ι) : ‖y z x i‖ ≤ D * max 1 ‖x‖ := by
      dsimp [y]
      calc
        _ ≤ ‖(x i : ℂ)‖ + ‖z * (b i : ℂ)‖ := norm_add_le _ _
        _ ≤ max 1 ‖x‖ + R * ‖b‖ := by
          rw [norm_real, norm_mul, norm_real]
          exact add_le_add ((norm_le_pi_norm x i).trans (le_max_right _ _))
            (mul_le_mul hzR (norm_le_pi_norm b i) (norm_nonneg _) hR)
        _ ≤ _ := by
          change _ ≤ (1 + R * ‖b‖) * _
          simp only [add_mul, one_mul]
          exact add_le_add_right
            (le_mul_of_one_le_right (mul_nonneg hR (norm_nonneg b)) (le_max_left 1 ‖x‖)) (max 1 ‖x‖)
    apply hmajor x _ _ _ (sdModel_gaussian_translate_lower hA x b z hzR)
    simpa only [M, mul_pow, mul_assoc] using norm_eval_le_loopWick P hρ hy
  have hhol := sdModel_differentiable_integral_of_holomorphic volume F hF hd
    (fun w => ⟨1, zero_lt_one, hbound w⟩)
  let G (x : ι → ℝ) := eval (fun i => (x i : ℂ)) P *
    exp (-sdModelGaussianQuadratic A (fun i => (x i : ℂ)))
  have hreal (t : ℝ) : (∫ x, F (t : ℂ) x) = ∫ x, G x := by
    let := isAddHaarMeasure_volume_pi ι
    convert integral_add_right_eq_self (μ := volume) G (t • b) using 1
    congr 1
    funext x
    simp only [F, y, G, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_add, ofReal_mul]
  exact congrFun (sdModel_eq_const_of_realAxis hhol _ hreal) u

end QED.ChainProof.SetDModel
