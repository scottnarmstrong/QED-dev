/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelGaussianBound

/-!
# Coercivity under quadratic perturbations

A perturbation with at most quadratic growth preserves a fixed positive
reference bound in a sufficiently small interval about the base parameter.
-/

public section

open Complex Matrix
open QED.Integration.LoopWick

namespace QED.ChainProof.SetDModel

/-- Halving a real positive definite reference matrix preserves positivity. -/
theorem sdModel_posDef_half {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) : ((1 / 2 : ℝ) • A).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (hA.1.smul (by simp [IsSelfAdjoint])) ?_
  intro x hx
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos (by norm_num) (hA.dotProduct_mulVec_pos hx)

/-- A sufficiently small quadratic perturbation consumes at most half the
coercivity of the reference form. -/
theorem sdModel_gaussian_perturbation_lower {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (Q D : (ι → ℝ) → ℂ) (C : ℝ)
    (hQ : ∀ x, x ⬝ᵥ A *ᵥ x - C ≤ (Q x).re) {M : ℝ} (hM : 0 ≤ M)
    (hD : ∀ x, ‖D x‖ ≤ M * (max 1 ‖x‖) ^ 2) :
    ∃ B : Matrix ι ι ℝ, B.PosDef ∧ ∃ c : ℝ, 0 < c ∧
      ∀ t : ℝ, |t| < c → ∀ x, x ⬝ᵥ B *ᵥ x - (C + 1) ≤ (Q x + (t : ℂ) * D x).re := by
  obtain ⟨k, hk, hco⟩ := loopWick_quadratic_coercive hA
  let c := min 1 (k / 2) / (M + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨_, sdModel_posDef_half hA, c, hc, fun t ht x => ?_⟩
  have htM : |t| * M ≤ min 1 (k / 2) := by
    have hh := (lt_div_iff₀ (show 0 < M + 1 by positivity)).mp ht
    nlinarith only [hh, abs_nonneg t]
  have hnorm : (max 1 ‖x‖) ^ 2 ≤ 1 + ‖x‖ ^ 2 := by
    rcases le_total 1 ‖x‖ with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h, one_pow]
      linarith only [sq_nonneg ‖x‖]
  have hlin : -(t * (D x).re) ≤ |t| * ‖D x‖ := by
    calc
      _ ≤ |t * (D x).re| := neg_le_abs _
      _ ≤ _ := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_re_le_norm _) (abs_nonneg _)
  have h₁ := mul_le_mul_of_nonneg_left (hD x) (abs_nonneg t)
  have h₂ := mul_le_mul_of_nonneg_left hnorm (mul_nonneg (abs_nonneg t) hM)
  have h₃ := mul_le_mul_of_nonneg_right (htM.trans (min_le_right _ _)) (sq_nonneg ‖x‖)
  have h := hQ x
  have hx := hco x
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, add_re, mul_re,
    ofReal_re, ofReal_im, zero_mul, sub_zero]
  nlinarith only [hlin, h₁, h₂, h₃, h, hx, htM.trans (min_le_left _ _)]

end QED.ChainProof.SetDModel
