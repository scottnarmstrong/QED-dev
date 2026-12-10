/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopWickGrowth
import Mathlib.Analysis.Complex.Exponential

/-!
# An integrable Gaussian bound for polynomial growth

A real positive definite reference form controls complex Gaussian factors on
fixed affine contours. This bound also applies to the extra polynomial
multipliers introduced by derivatives in the Schwinger parameters.
-/

public section

open Complex Matrix MeasureTheory Filter
open QED.Integration.LoopWick

namespace QED.ChainProof.SetDModel

private theorem exp_neg_le_inv_pow {Q : ℝ} (hQ : 0 ≤ Q) (n : ℕ) :
    Real.exp (-Q) ≤ ((n.factorial : ℝ) * Real.exp 1) * ((1 + Q) ^ n)⁻¹ := by
  have h := Real.pow_div_factorial_le_exp (1 + Q) (show 0 ≤ 1 + Q by positivity) n
  have h₁ := (div_le_iff₀ (show 0 < (n.factorial : ℝ) by exact_mod_cast n.factorial_pos)).mp h
  have hd : 0 < (1 + Q) ^ n := by positivity
  apply (le_div_iff₀ hd).mpr
  rw [Real.exp_add] at h₁
  calc
    _ ≤ Real.exp (-Q) * (Real.exp 1 * Real.exp Q * (n.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le
    _ = _ := by
      calc
        _ = (Real.exp (-Q) * Real.exp Q) * (Real.exp 1 * (n.factorial : ℝ)) := by ring
        _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_comm]

/-- A common quadratic lower bound gives an integrable majorant for complex
exponentials with polynomially growing multipliers. -/
theorem sdModel_gaussian_growth_majorant {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (d : ℕ) {M : ℝ} (hM : 0 ≤ M) (C : ℝ) :
    ∃ B : (ι → ℝ) → ℝ, Integrable B ∧
      ∀ (x : ι → ℝ) (p q : ℂ), ‖p‖ ≤ M * (max 1 ‖x‖) ^ d →
        x ⬝ᵥ A *ᵥ x - C ≤ q.re → ‖p * exp (-q)‖ ≤ B x := by
  let n := d + Fintype.card ι + 1
  let W (x : ι → ℝ) := M * (max 1 ‖x‖) ^ d
  let Q (x : ι → ℝ) := x ⬝ᵥ A *ᵥ x
  have hQ (x : ι → ℝ) : 0 ≤ Q x := by
    simpa only [Q, star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg x
  have hW (x : ι → ℝ) : 0 ≤ W x := by
    exact mul_nonneg hM (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
  have hc : Continuous (fun x => (W x : ℂ)) :=
    continuous_ofReal.comp (continuous_const.mul
      ((continuous_const.max continuous_norm).pow d))
  have hs : ((d : ℝ) + Fintype.card ι) / 2 < (n : ℂ).re := by
    simp only [n, Nat.cast_add, Nat.cast_one, add_re, one_re, natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  have hw : (1 : ℂ) ∈ slitPlane := one_mem_slitPlane
  have hi := integrable_growth_mul_quadratic_cpow_loopWick hA hw hs hc hM
    (fun x => by rw [norm_real, Real.norm_of_nonneg (hW x)])
  let a := Real.exp C * ((n.factorial : ℝ) * Real.exp 1)
  have he (x : ι → ℝ) :
      ‖(W x : ℂ) * ((Q x : ℂ) + 1) ^ (-(n : ℂ))‖ =
        W x * ((1 + Q x) ^ n)⁻¹ := by
    rw [cpow_neg, cpow_natCast, norm_mul, norm_inv, norm_pow,
      norm_real, Real.norm_of_nonneg (hW x), ← ofReal_one, ← ofReal_add,
      norm_real, Real.norm_of_nonneg (add_nonneg (hQ x) zero_le_one), add_comm (Q x)]
  have hB : Integrable (fun x => a * (W x * ((1 + Q x) ^ n)⁻¹)) := by
    exact (hi.norm.const_mul a).congr (Eventually.of_forall fun x => congrArg (a * ·) (he x))
  refine ⟨_, hB, fun x p q hp hq => ?_⟩
  rw [norm_mul, norm_exp, neg_re]
  have hex : Real.exp (-q.re) ≤ Real.exp C * Real.exp (-Q x) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    change Q x - C ≤ q.re at hq
    linarith only [hq]
  calc
    _ ≤ W x * (Real.exp C * Real.exp (-Q x)) :=
      mul_le_mul hp hex (Real.exp_pos _).le (hW x)
    _ ≤ W x * (Real.exp C * (((n.factorial : ℝ) * Real.exp 1) * ((1 + Q x) ^ n)⁻¹)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (exp_neg_le_inv_pow (hQ x) n) (Real.exp_pos _).le) (hW x)
    _ = _ := by dsimp only [a]; ring

/-- Polynomial growth times a coercive complex Gaussian is absolutely integrable. -/
theorem sdModel_integrable_mul_gaussian_of_growth {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (d : ℕ) {M : ℝ} (hM : 0 ≤ M) (C : ℝ)
    {p q : (ι → ℝ) → ℂ} (hp : Measurable p) (hq : Measurable q)
    (hP : ∀ x, ‖p x‖ ≤ M * (max 1 ‖x‖) ^ d)
    (hQ : ∀ x, x ⬝ᵥ A *ᵥ x - C ≤ (q x).re) :
    Integrable (fun x => p x * exp (-q x)) := by
  obtain ⟨B, hB, h⟩ := sdModel_gaussian_growth_majorant hA d hM C
  exact hB.mono' (hp.mul (continuous_exp.measurable.comp hq.neg)).aestronglyMeasurable
    (Eventually.of_forall fun x => h x (p x) (q x) (hP x) (hQ x))

end QED.ChainProof.SetDModel
