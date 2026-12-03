/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopWickCov
import QED.Integration.LoopWickSpatial
import QED.Integration.SpatialIntegralSix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The scalar Gaussian in the Schwinger normalization

Each spacetime column contributes the same loop determinant. The full
constant Gaussian therefore has determinant factor U⁻² and loop measure
factor π^(2L).
-/

public section

open Matrix MeasureTheory Complex
open scoped MatrixOrder
open QED.Integration.LoopWick

namespace QED.ChainProof.SetDModel

private theorem integral_gaussian_quadratic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    (∫ t : ι → ℝ, Real.exp (-(t ⬝ᵥ A *ᵥ t))) =
      (Real.sqrt A.det)⁻¹ * (Real.sqrt Real.pi) ^ Fintype.card ι := by
  let B := CFC.sqrt A
  have hB : B.PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hBt : Bᵀ = B := by rw [← conjTranspose_eq_transpose_of_trivial, hB.isHermitian.eq]
  have hBB : B * B = A := by
    simpa only [pow_two] using CFC.sq_sqrt A hA.posSemidef.nonneg
  have hdet : B.det = Real.sqrt A.det := by
    simpa only [RCLike.sqrt_real, abs_of_nonneg hA.det_pos.le] using hA.posSemidef.det_sqrt
  have hdetpos : 0 < B.det := hdet ▸ Real.sqrt_pos.2 hA.det_pos
  have hQ (t : ι → ℝ) : t ⬝ᵥ A *ᵥ t = ∑ i, (B *ᵥ t) i ^ 2 := by
    calc
      _ = t ⬝ᵥ Bᵀ *ᵥ (B *ᵥ t) := by rw [mulVec_mulVec, hBt, hBB]
      _ = _ := by
        rw [dotProduct_transpose_mulVec, dotProduct]
        simp only [pow_two]
  simp_rw [hQ]
  have hchange : (∫ t : ι → ℝ, Real.exp (-(∑ i, (B *ᵥ t) i ^ 2))) =
      |B.det|⁻¹ * (∫ t : ι → ℝ, Real.exp (-(∑ i, t i ^ 2))) := by
    apply Complex.ofReal_injective
    simpa only [integral_complex_ofReal, Complex.real_smul, ofReal_mul] using
      (QED.Integration.Spatial.integral_comp_mulVec hdetpos.ne'
        (fun t => (Real.exp (-(∑ i, t i ^ 2)) : ℂ)))
  rw [hchange, abs_of_pos hdetpos, hdet]
  simp_rw [← Finset.sum_neg_distrib, Real.exp_sum]
  rw [integral_fintype_prod_volume_eq_pow (fun t : ℝ => Real.exp (-(t ^ 2)))]
  have h (t : ℝ) : -(t ^ 2) = (-1 : ℝ) * t ^ 2 := (neg_one_mul _).symm
  simp_rw [h]
  rw [integral_gaussian, div_one]

private theorem euclQuad_eq_block {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ)
    (x : Fin L × Fin 4 → ℝ) :
    euclQuad A ((MeasurableEquiv.curry (Fin L) (Fin 4) ℝ) x) =
      x ⬝ᵥ blockDiagonal (fun _ : Fin 4 => A) *ᵥ x := by
  rw [dotProduct_blockDiagonal_loopWick]
  simp only [euclQuad, dotProduct, mulVec, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ => by
    change A r t * (x (r,c) * x (t,c)) = x (r,c) * (A r t * x (t,c))
    ring

/-- Scalar centered exponential integral, with the four columns kept explicit
through the repeated block determinant. -/
theorem sdModel_integral_exp_euclQuad {L : ℕ} {A : Matrix (Fin L) (Fin L) ℝ}
    (hA : A.PosDef) (v : ℝ) :
    (∫ ℓ : Fin L → Fin 4 → ℝ, exp (-(euclQuad A ℓ + v : ℝ))) =
      (Real.pi : ℂ) ^ (2 * L) * ((A.det : ℂ) ^ 2)⁻¹ * exp (-(v : ℂ)) := by
  let B := blockDiagonal (fun _ : Fin 4 => A)
  let e := MeasurableEquiv.curry (Fin L) (Fin 4) ℝ
  have he : MeasurePreserving e volume volume := measurePreserving_loopWick_curry L 4
  have hdet : B.det = A.det ^ 4 := by simp [B, det_blockDiagonal]
  have hb : B.PosDef := posDef_blockDiagonal_loopWick hA
  have hs : Real.sqrt B.det = A.det ^ 2 := by
    rw [hdet, show (4 : ℕ) = 2 * 2 by decide, pow_mul,
      Real.sqrt_sq (pow_nonneg hA.det_pos.le _)]
  have hp : (Real.sqrt Real.pi) ^ Fintype.card (Fin L × Fin 4) = Real.pi ^ (2 * L) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      show L * 4 = 2 * (2 * L) by omega, pow_mul, Real.sq_sqrt Real.pi_pos.le]
  have hg := integral_gaussian_quadratic hb
  rw [hs, hp] at hg
  dsimp only [B] at hg
  rw [← he.integral_comp e.measurableEmbedding]
  simp only [e, euclQuad_eq_block, ofReal_add, neg_add, exp_add, integral_mul_const, ← ofReal_neg,
    ← ofReal_exp, integral_complex_ofReal, hg, ofReal_mul, ofReal_inv, ofReal_pow]
  ring

end QED.ChainProof.SetDModel
