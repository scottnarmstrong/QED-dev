/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardParamPower
import Mathlib.Analysis.Normed.Group.Constructions

/-! # Momentum-space products of positive line factors -/

public section

open MeasureTheory Filter
open QED.ChainProof.SetALinkV

namespace QED.ChainProof.SetDWard

theorem sd_radial_square_le_shifted (x b : ℝ) :
    nu x ^ 2 ≤ 2 * (1 + |b|) ^ 2 * (1 + (x + b) ^ 2) := by
  have hx : |x| ≤ |x + b| + |b| := by
    simpa only [abs_neg, add_assoc, add_neg_cancel, add_zero]
      using (abs_add_le (x + b) (-b))
  have h := mul_nonneg (abs_nonneg b) (abs_nonneg (x + b))
  have hr : nu x ≤ (1 + |b|) * (1 + |x + b|) := by
    simp only [nu, Real.norm_eq_abs]
    nlinarith
  have hp := pow_le_pow_left₀ (nu_pos x).le hr 2
  rw [mul_pow] at hp
  have hab : (1 + |x + b|) ^ 2 ≤ 2 * (1 + (x + b) ^ 2) := by
    nlinarith only [sq_nonneg (1 - |x + b|), sq_abs (x + b)]
  linarith only [hp, mul_le_mul_of_nonneg_left hab (sq_nonneg (1 + |b|)),
    show (1 + |b|) ^ 2 * (2 * (1 + (x + b) ^ 2)) =
      2 * (1 + |b|) ^ 2 * (1 + (x + b) ^ 2) by ring]

theorem sd_radial_square_le_euclidean (x : Fin 4 → ℝ) {c : ℝ} (hc : 0 < c) :
    nu x ^ 2 ≤ (2 * (1 + c⁻¹)) * (c + ∑ μ, x μ ^ 2) := by
  have hsum : 0 ≤ ∑ μ, x μ ^ 2 := Finset.sum_nonneg fun μ _ => sq_nonneg (x μ)
  have hn : ‖x‖ ^ 2 ≤ ∑ μ, x μ ^ 2 := by
    have hle : ‖x‖ ≤ Real.sqrt (∑ μ, x μ ^ 2) :=
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun μ => by
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun μ => x μ ^ 2)
          (fun j _ => sq_nonneg (x j)) (Finset.mem_univ _))
    exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (Real.sq_sqrt hsum)
  have hc' : c⁻¹ * c = 1 := inv_mul_cancel₀ hc.ne'
  have hh : 0 ≤ c⁻¹ * ∑ μ, x μ ^ 2 := by positivity
  simp only [nu]
  nlinarith only [sq_nonneg (1 - ‖x‖), hn, hc', hh, hc]

private theorem sd_pos_factor_le {x D C : ℝ} (hx : 0 < x) (hD : 0 < D)
    (hd : x ^ 2 ≤ C * D) {d k : ℕ} (h : d ≤ 2 * k) :
    x ^ d * (D ^ k)⁻¹ ≤ C ^ k * (x ^ (2 * k - d))⁻¹ := by
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hD _) (pow_pos hx _),
    ← pow_add, Nat.add_sub_of_le h, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (pow_nonneg hx.le _) hd _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Factorwise radial decay transfers integrability of an allocated basis bound to the
positive momentum product, with arbitrary denominator multiplicities. -/
theorem sd_integrable_positive_lines {m : ℕ} (a : Fin m → Fin 3 → ℤ)
    (d k : Fin m → ℕ) (D : Fin m → (Fin 3 → E) → ℝ)
    (hD : ∀ i, Measurable (D i)) (hp : ∀ i ℓ, 0 < D i ℓ)
    (C : Fin m → ℝ)
    (hbound : ∀ i ℓ, nu (linF (a i) ℓ) ^ 2 ≤ C i * D i ℓ)
    (hd : ∀ i, d i ≤ 2 * k i)
    (h : Integrable (majF (E := E) a (fun i => 2 * k i - d i))) :
    Integrable fun ℓ => (∏ i, nu (linF (a i) ℓ) ^ d i) * ∏ i, (D i ℓ ^ k i)⁻¹ := by
  refine (h.const_mul (∏ i, C i ^ k i)).mono' ?_ (Eventually.of_forall fun ℓ => ?_)
  · exact ((Finset.measurable_prod _ fun i _ =>
      ((continuous_const.add (continuous_linF (E := E) (a i)).norm).pow _).measurable).mul
      (Finset.measurable_prod _ fun i _ => ((hD i).pow_const _).inv)).aestronglyMeasurable
  · have hn : 0 ≤ (∏ i, nu (linF (a i) ℓ) ^ d i) * ∏ i, (D i ℓ ^ k i)⁻¹ := by
      exact mul_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (nu_pos _).le _)
        (Finset.prod_nonneg fun i _ => inv_nonneg.mpr (pow_nonneg (hp i ℓ).le _))
    rw [Real.norm_of_nonneg hn, ← Finset.prod_mul_distrib]
    simp only [majF, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i _ =>
      mul_nonneg (pow_nonneg (nu_pos _).le _) (inv_nonneg.mpr (pow_nonneg (hp i ℓ).le _)))
      (fun i _ => sd_pos_factor_le (nu_pos _) (hp i ℓ) (hbound i ℓ) (hd i))

end QED.ChainProof.SetDWard

end
