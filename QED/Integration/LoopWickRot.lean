/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopWickSpatial
public import QED.Frozen.TwoLoop.JointEnergyFirstIntegral
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Energy-first Wick rotation for positive definite loop matrices. -/

public section

open Complex Matrix MeasureTheory MvPolynomial
open scoped Real

namespace QED.Integration.LoopWick

open QED.Integration.Spatial (quadForm)

/-- The Minkowski loop quadratic form, in the mostly-plus convention. -/
@[expose] def minkQuad {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ) (ℓ : Fin L → Fin 4 → ℝ) : ℝ :=
  ∑ s, ∑ t, A s t * (-(ℓ s 0 * ℓ t 0) + ∑ c : Fin 3, ℓ s c.succ * ℓ t c.succ)

/-- The Euclidean loop quadratic form. -/
@[expose] def euclQuad {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ) (ℓ : Fin L → Fin 4 → ℝ) : ℝ :=
  ∑ s, ∑ t, A s t * ∑ μ, ℓ s μ * ℓ t μ

/-- The Wick map on numerator arguments: the energy component becomes the imaginary energy. -/
@[expose] noncomputable def wickArg {L : ℕ} (ℓE : Fin L → Fin 4 → ℝ) : Fin L × Fin 4 → ℂ :=
  fun sμ => if sμ.2 = 0 then I * (ℓE sμ.1 0 : ℂ) else (ℓE sμ.1 sμ.2 : ℂ)

private theorem minkQuad_finCons_loopWick {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ)
    (t : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ) :
    minkQuad A (fun r => Fin.cons (t r) (v r)) = -(t ⬝ᵥ A *ᵥ t) + quadForm A v := by
  simp only [minkQuad, QED.Integration.Spatial.quadForm_eq_sum, Fin.cons_zero, Fin.cons_succ,
    mul_add, Finset.sum_add_distrib, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

private theorem loopWick_phase {z : ℂ} (hz : z.im < 0) (L n : ℕ) :
    (-1 : ℂ) ^ n * (-z) ^ ((L : ℂ) / 2 - n) =
      I ^ L * z ^ ((L : ℂ) / 2 - n) := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hlog : log (-z) = log z + π * I := by
    apply Complex.ext
    · simp [log_re, mul_re]
    · simp [log_im, arg_neg_eq_arg_add_pi_of_im_neg hz, mul_im]
  rw [cpow_def_of_ne_zero (neg_ne_zero.mpr hz0), cpow_def_of_ne_zero hz0, hlog]
  rw [show (log z + π * I) * ((L : ℂ) / 2 - n) =
    log z * ((L : ℂ) / 2 - n) + (L * (π / 2 * I) + n * (-(π * I))) by ring,
    exp_add, exp_add, exp_nat_mul, exp_nat_mul, exp_pi_div_two_mul_I, exp_neg_pi_mul_I]
  rw [show (-1 : ℂ) ^ n * (exp (log z * ((L : ℂ) / 2 - n)) * (I ^ L * (-1) ^ n)) =
    ((-1 : ℂ) ^ n * (-1) ^ n) * (I ^ L * exp (log z * ((L : ℂ) / 2 - n))) by ring,
    ← mul_pow]
  norm_num

/-- The energy kernel in principal-branch form with the Wick phase. -/
theorem integral_energy_kernel_loopWick {L : ℕ} {A : Matrix (Fin L) (Fin L) ℝ}
    (hA : A.PosDef) {z : ℂ} (hz : z.im < 0) {n : ℕ} (hn : L < 2 * n) :
    ∫ t : Fin L → ℝ, ((-((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + z) ^ n)⁻¹ =
      (I ^ L * (π : ℂ) ^ ((L : ℂ) / 2) * (Gamma ((n : ℂ) - L / 2) / Gamma n) *
        ((Real.sqrt A.det : ℝ) : ℂ)⁻¹) * z ^ ((L : ℂ) / 2 - n) := by
  rw [integral_inv_neg_quadratic_add_pow hA hz hn]
  rw [show (-1 : ℂ) ^ n * (π : ℂ) ^ ((L : ℂ) / 2) *
    (Gamma ((n : ℂ) - L / 2) / Gamma n) * ((Real.sqrt A.det : ℝ) : ℂ)⁻¹ *
    (-z) ^ ((L : ℂ) / 2 - n) =
    ((-1 : ℂ) ^ n * (-z) ^ ((L : ℂ) / 2 - n)) * (π : ℂ) ^ ((L : ℂ) / 2) *
      (Gamma ((n : ℂ) - L / 2) / Gamma n) * ((Real.sqrt A.det : ℝ) : ℂ)⁻¹ by ring]
  rw [loopWick_phase hz L n]
  ring

private theorem inner_energyFirst_inv_minkQuad_loopWick {L : ℕ}
    {A : Matrix (Fin L) (Fin L) ℝ} (hA : A.PosDef) {w : ℂ} (hw : w.im < 0)
    {n : ℕ} (hn : L < 2 * n) (v : Fin L → Fin 3 → ℝ) :
    ∫ t : Fin L → ℝ, ((((minkQuad A (fun r => Fin.cons (t r) (v r)) : ℝ) : ℂ) + w) ^ n)⁻¹ =
      (I ^ L * (π : ℂ) ^ ((L : ℂ) / 2) * (Gamma ((n : ℂ) - L / 2) / Gamma n) *
        ((Real.sqrt A.det : ℝ) : ℂ)⁻¹) * (((quadForm A v : ℝ) : ℂ) + w) ^ ((L : ℂ) / 2 - n) := by
  have hz : (((quadForm A v : ℝ) : ℂ) + w).im < 0 := by simpa
  simp_rw [minkQuad_finCons_loopWick, ofReal_add, ofReal_neg, add_assoc]
  exact integral_energy_kernel_loopWick hA hz hn

/-- P1.7 closed form at constant numerator. -/
theorem jointEnergyFirstIntegral_inv_minkQuad_pow {L : ℕ}
    {A : Matrix (Fin L) (Fin L) ℝ} (hA : A.PosDef) {w : ℂ} (hw : w.im < 0) {n : ℕ}
    (hn : 4 * L < 2 * n) :
    QED.TwoLoop.jointEnergyFirstIntegral L (fun ℓ => ((((minkQuad A ℓ : ℝ) : ℂ) + w) ^ n)⁻¹) =
      (I * (π : ℂ) ^ 2) ^ L * (Gamma ((n : ℂ) - 2 * L) / Gamma n) *
        ((A.det ^ 2 : ℝ) : ℂ)⁻¹ * w ^ (2 * (L : ℂ) - n) := by
  let s := (n : ℂ) - (L : ℂ) / 2
  have hs : 3 * (L : ℝ) / 2 < s.re := by
    have hh : (4 : ℝ) * L < (2 : ℝ) * n := by exact_mod_cast hn
    simp [s, sub_re, div_ofNat_re]
    linarith
  have hw' : w ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr hw.ne)
  rw [QED.TwoLoop.jointEnergyFirstIntegral]
  simp_rw [inner_energyFirst_inv_minkQuad_loopWick hA hw (by omega : L < 2 * n)]
  rw [show (L : ℂ) / 2 - n = -s by dsimp [s]; ring, integral_const_mul,
    integral_quadForm_add_cpow hA hw' hs]
  have hΓ : Gamma s ≠ 0 :=
    Gamma_ne_zero_of_re_pos ((by positivity : 0 ≤ 3 * (L : ℝ) / 2).trans_lt hs)
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have he : (π : ℂ) ^ ((L : ℂ) / 2) * (π : ℂ) ^ (3 * (L : ℂ) / 2) = ((π : ℂ) ^ 2) ^ L := by
    rw [← cpow_add _ _ hp, ← pow_mul, ← cpow_natCast]
    push_cast
    congr 1
    ring
  have hdet : ((Real.sqrt A.det : ℝ) : ℂ) ^ 4 = ((A.det ^ 2 : ℝ) : ℂ) := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, ← ofReal_pow, Real.sq_sqrt hA.det_pos.le]
    rw [ofReal_pow]
  have hs1 : s - 3 * L / 2 = (n : ℂ) - 2 * L := by dsimp [s]; ring
  have hs2 : 3 * (L : ℂ) / 2 - s = 2 * (L : ℂ) - n := by dsimp [s]; ring
  rw [hs1, hs2, mul_pow, ← he, ← hdet]
  change _ * (Gamma s / _) * _ * _ = _ at *
  push_cast
  field_simp [hΓ]

end QED.Integration.LoopWick
