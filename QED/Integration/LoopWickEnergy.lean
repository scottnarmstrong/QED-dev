/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopWickBeta
public import Mathlib.LinearAlgebra.Matrix.PosDef
import QED.Integration.SpatialIntegralSix
import QED.DimReg.OneLoopBridgeNum
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! Quadratic integrals in finite dimension and the loop energy integral. -/

public section

open Complex MeasureTheory Matrix Set
open scoped Real MatrixOrder

namespace QED.Integration.LoopWick

private theorem loopWick_sqFactor {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.PosDef) :
    ∃ B : Matrix (Fin D) (Fin D) ℝ, B.det = Real.sqrt A.det ∧
      ∀ t : Fin D → ℝ, t ⬝ᵥ A *ᵥ t = ∑ i, (B *ᵥ t) i ^ 2 := by
  let B := CFC.sqrt A
  have hB : B.PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hBt : Bᵀ = B := by
    rw [← conjTranspose_eq_transpose_of_trivial, hB.isHermitian.eq]
  have hBB : B * B = A := by
    simpa only [pow_two] using CFC.sq_sqrt A hA.posSemidef.nonneg
  refine ⟨B, ?_, fun t => ?_⟩
  · simpa only [RCLike.sqrt_real, abs_of_nonneg hA.det_pos.le] using hA.posSemidef.det_sqrt
  · calc
      _ = t ⬝ᵥ Bᵀ *ᵥ (B *ᵥ t) := by rw [mulVec_mulVec, hBt, hBB]
      _ = _ := by
        rw [dotProduct_transpose_mulVec, dotProduct]
        simp only [pow_two]

private theorem integral_radial_add_cpow_loopWick {D : ℕ} {s w : ℂ}
    (hw : w ∈ slitPlane) (hs : (D : ℝ) / 2 < s.re) :
    ∫ t : Fin D → ℝ, (((∑ i, t i ^ 2 : ℝ) : ℂ) + w) ^ (-s) =
      (π : ℂ) ^ ((D : ℂ) / 2) * (Gamma (s - D / 2) / Gamma s) * w ^ ((D : ℂ) / 2 - s) := by
  cases D with
  | zero =>
    have hs' : 0 < s.re := by simpa using hs
    rw [Measure.volume_pi_eq_dirac]
    simp [Gamma_ne_zero_of_re_pos hs']
  | succ D =>
    let a : ℝ := ((D + 1 : ℕ) : ℝ) / 2
    have ha : 0 < a := by dsimp [a]; positivity
    have haC : (a : ℂ) = ((D + 1 : ℕ) : ℂ) / 2 := by simp [a]
    have hΓ : Gamma (a : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa)
    change (∫ t : Fin (D + 1) → ℝ, (fun r : ℝ => ((r : ℂ) + w) ^ (-s)) (∑ i, t i ^ 2)) = _
    rw [QED.DimReg.OneLoopBridgeNum.integral_radial (Nat.succ_pos D)
      (fun r : ℝ => ((r : ℂ) + w) ^ (-s))]
    change (π ^ a / Real.Gamma a) •
      (∫ r in Ioi (0 : ℝ), r ^ (a - 1) • ((r : ℂ) + w) ^ (-s)) = _
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun r : ℝ =>
      (r : ℂ) ^ ((a : ℂ) - 1) * ((r : ℂ) + w) ^ (-s)) (fun r hr => by
        rw [Complex.real_smul, ofReal_cpow (le_of_lt hr), ofReal_sub, ofReal_one]),
      integral_Ioi_rpow_mul_add_cpow ha hs hw, Complex.real_smul, ofReal_div,
      ofReal_cpow Real.pi_pos.le, ← Gamma_ofReal]
    rw [← haC]
    field_simp

/-- The shifted positive-definite quadratic integral in finite dimension. -/
theorem integral_dotProduct_mulVec_add_cpow_loopWick {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ}
    (hA : A.PosDef) {w s : ℂ} (hw : w ∈ slitPlane) (hs : (D : ℝ) / 2 < s.re) :
    ∫ t : Fin D → ℝ, (((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + w) ^ (-s) =
      (π : ℂ) ^ ((D : ℂ) / 2) * (Gamma (s - D / 2) / Gamma s) *
        ((Real.sqrt A.det : ℝ) : ℂ)⁻¹ * w ^ ((D : ℂ) / 2 - s) := by
  obtain ⟨B, hdet, hB⟩ := loopWick_sqFactor hA
  have hdetpos : 0 < B.det := hdet ▸ Real.sqrt_pos.2 hA.det_pos
  simp_rw [hB]
  rw [QED.Integration.Spatial.integral_comp_mulVec hdetpos.ne'
    (fun t => (((∑ i, t i ^ 2 : ℝ) : ℂ) + w) ^ (-s)),
    integral_radial_add_cpow_loopWick hw hs, abs_of_pos hdetpos, hdet,
    Complex.real_smul, ofReal_inv]
  ring

private theorem integrable_radial_add_cpow_loopWick {D : ℕ} {s w : ℂ}
    (hw : w ∈ slitPlane) (hs : (D : ℝ) / 2 < s.re) :
    Integrable (fun t : Fin D → ℝ => (((∑ i, t i ^ 2 : ℝ) : ℂ) + w) ^ (-s)) := by
  cases D with
  | zero =>
    rw [Measure.volume_pi_eq_dirac]
    simp
  | succ D =>
    let a : ℝ := ((D + 1 : ℕ) : ℝ) / 2
    have ha : 0 < a := by dsimp [a]; positivity
    have hbeta := integrableOn_rpow_mul_add_cpow_loopWick ha hs hw
    let g (t : ℝ) := t ^ (a - 1) • (((t : ℂ) + w) ^ (-s))
    have hg : IntegrableOn g (Ioi 0) := by
      refine hbeta.congr_fun (fun t ht => ?_) measurableSet_Ioi
      dsimp only [g]
      rw [Complex.real_smul, ofReal_cpow (le_of_lt ht), ofReal_sub, ofReal_one]
    have hsub := (integrableOn_Ioi_comp_rpow_iff' g (p := 2) two_ne_zero).2 hg
    have : Nontrivial (EuclideanSpace ℝ (Fin (D + 1))) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
    change Integrable
      (fun t : Fin (D + 1) → ℝ => (fun r : ℝ => ((r : ℂ) + w) ^ (-s)) (∑ i, t i ^ 2))
    rw [QED.Integration.Spatial.integrable_sum_sq_iff_integrable_euclidean
      (h := fun r : ℝ => ((r : ℂ) + w) ^ (-s))]
    change Integrable (fun x : EuclideanSpace ℝ (Fin (D + 1)) =>
      (fun r : ℝ => (((r ^ 2 : ℝ) : ℂ) + w) ^ (-s)) ‖x‖)
    rw [integrable_fun_norm_addHaar volume
      (f := fun r : ℝ => (((r ^ 2 : ℝ) : ℂ) + w) ^ (-s))]
    refine hsub.congr_fun (fun r hr => ?_) measurableSet_Ioi
    have hr' : 0 < r := hr
    simp only [g, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, smul_smul]
    have hpow : r * (r ^ (2 : ℝ)) ^ (a - 1) = r ^ (D + 1 - 1) := by
      rw [← Real.rpow_mul hr'.le, ← Real.rpow_natCast]
      nth_rw 1 [← Real.rpow_one r]
      rw [← Real.rpow_add hr', Nat.cast_sub (Nat.succ_pos D)]
      congr 1
      dsimp [a]
      push_cast
      ring
    rw [hpow, Real.rpow_two, finrank_euclideanSpace_fin]

/-- Absolute convergence of the shifted positive-definite quadratic integral. -/
theorem integrable_dotProduct_mulVec_add_cpow_loopWick {D : ℕ}
    {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.PosDef) {w s : ℂ}
    (hw : w ∈ slitPlane) (hs : (D : ℝ) / 2 < s.re) :
    Integrable (fun t : Fin D → ℝ => (((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + w) ^ (-s)) := by
  obtain ⟨B, hdet, hB⟩ := loopWick_sqFactor hA
  have hdetpos : 0 < B.det := hdet ▸ Real.sqrt_pos.2 hA.det_pos
  simp_rw [hB]
  exact (QED.Integration.Spatial.integrable_comp_mulVec_iff hdetpos.ne'
    (g := fun t => (((∑ i, t i ^ 2 : ℝ) : ℂ) + w) ^ (-s))).2
      (integrable_radial_add_cpow_loopWick hw hs)

/-- P1.2 energy integral at L loops. -/
theorem integral_inv_neg_quadratic_add_pow {L : ℕ} {A : Matrix (Fin L) (Fin L) ℝ}
    (hA : A.PosDef) {w : ℂ} (hw : w.im < 0) {n : ℕ} (hn : L < 2 * n) :
    ∫ t : Fin L → ℝ, ((-((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + w) ^ n)⁻¹ =
      (-1 : ℂ) ^ n * (π : ℂ) ^ ((L : ℂ) / 2) * (Gamma ((n : ℂ) - L / 2) / Gamma n) *
        ((Real.sqrt A.det : ℝ) : ℂ)⁻¹ * (-w) ^ ((L : ℂ) / 2 - n) := by
  have hslit : -w ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr (by simp; exact hw.ne))
  have hn' : (L : ℝ) / 2 < (n : ℂ).re := by
    simp only [natCast_re]
    have h : (L : ℝ) < 2 * (n : ℝ) := by exact_mod_cast hn
    linarith
  calc
    _ = ∫ t : Fin L → ℝ, (-1 : ℂ) ^ n * (((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + -w) ^ (-(n : ℂ)) := by
      congr 1
      funext t
      rw [show -((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + w =
        -1 * (((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + -w) by ring, mul_pow, mul_inv, cpow_neg, cpow_natCast]
      rw [← inv_pow (-1 : ℂ)]
      norm_num
    _ = _ := by
      rw [integral_const_mul, integral_dotProduct_mulVec_add_cpow_loopWick hA hslit hn']
      ring

/-- Absolute convergence of the loop energy integral. -/
theorem integrable_inv_neg_quadratic_add_pow_loopWick {L : ℕ}
    {A : Matrix (Fin L) (Fin L) ℝ} (hA : A.PosDef) {w : ℂ} (hw : w.im < 0)
    {n : ℕ} (hn : L < 2 * n) :
    Integrable (fun t : Fin L → ℝ => ((-((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + w) ^ n)⁻¹) := by
  have hslit : -w ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr (by simp; exact hw.ne))
  have hn' : (L : ℝ) / 2 < (n : ℂ).re := by
    simp only [natCast_re]
    have h : (L : ℝ) < 2 * (n : ℝ) := by exact_mod_cast hn
    linarith
  refine ((integrable_dotProduct_mulVec_add_cpow_loopWick hA hslit hn').const_mul
    ((-1 : ℂ) ^ n)).congr (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [show -((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + w =
    -1 * (((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + -w) by ring, mul_pow, mul_inv, cpow_neg, cpow_natCast,
    ← inv_pow (-1 : ℂ)]
  norm_num

end QED.Integration.LoopWick
