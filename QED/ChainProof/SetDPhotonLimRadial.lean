/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopWickRot
import QED.Integration.LoopParamEnergy
import Mathlib.Algebra.QuadraticDiscriminant

/-! # Radial bounds for the even three-loop Wick kernel -/

public section

open MeasureTheory Matrix Complex
open QED.Integration.LoopWick

namespace QED.ChainProof.SetDWard

private def sdWickIndex : Fin 12 ≃ Fin 3 × Fin 4 :=
  (finProdFinEquiv : Fin 3 × Fin 4 ≃ Fin (3 * 4)).symm

private def sdWickFlat : (Fin 12 → ℝ) ≃ᵐ (Fin 3 → Fin 4 → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 × Fin 4 => ℝ) sdWickIndex).trans
    (MeasurableEquiv.curry (Fin 3) (Fin 4) ℝ)

private theorem sd_wickFlat_measurePreserving : MeasurePreserving sdWickFlat volume volume :=
  (measurePreserving_loopWick_curry 3 4).comp
    (volume_measurePreserving_piCongrLeft _ sdWickIndex)

private def sdWickBlock (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 12) (Fin 12) ℝ :=
  (blockDiagonal fun _ : Fin 4 => A).submatrix sdWickIndex sdWickIndex

private theorem sd_wickBlock_det (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (sdWickBlock A).det = A.det ^ 4 := by
  rw [sdWickBlock, det_submatrix_equiv_self, det_blockDiagonal]
  simp

private theorem sd_wickBlock_posDef {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosDef) :
    (sdWickBlock A).PosDef :=
  (posDef_blockDiagonal_loopWick hA).submatrix sdWickIndex.injective

private theorem sd_wickQuad_columns {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ)
    (ℓ : Fin L → Fin 4 → ℝ) :
    euclQuad A ℓ = ∑ c : Fin 4, (fun r => ℓ r c) ⬝ᵥ A *ᵥ (fun r => ℓ r c) := by
  simp only [euclQuad, dotProduct, mulVec, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ => by ring

private theorem sd_wickFlat_quad (A : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 12 → ℝ) :
    euclQuad A (sdWickFlat x) = x ⬝ᵥ sdWickBlock A *ᵥ x := by
  let f := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 × Fin 4 => ℝ) sdWickIndex
  let C := blockDiagonal (fun _ : Fin 4 => A)
  have he (i : Fin 3 × Fin 4) : f x i = x (sdWickIndex.symm i) := by
    simpa only [Equiv.apply_symm_apply] using
      MeasurableEquiv.piCongrLeft_apply_apply sdWickIndex (β := fun _ => ℝ) x
        (sdWickIndex.symm i)
  have hx : x ⬝ᵥ sdWickBlock A *ᵥ x = f x ⬝ᵥ C *ᵥ f x := by
    simp only [dotProduct, mulVec, sdWickBlock, submatrix_apply, C]
    refine Fintype.sum_equiv sdWickIndex _ _ fun i => ?_
    congr 1
    · rw [he, Equiv.symm_apply_apply]
  rw [hx, dotProduct_blockDiagonal_loopWick, sd_wickQuad_columns]
  rfl

/-- The nonnegative Wick quadratic form is the sum of four positive column forms. -/
theorem sd_euclQuad_nonneg_of_posDef {L : ℕ} {A : Matrix (Fin L) (Fin L) ℝ}
    (hA : A.PosDef) (ℓ : Fin L → Fin 4 → ℝ) : 0 ≤ euclQuad A ℓ := by
  rw [sd_wickQuad_columns]
  exact Finset.sum_nonneg fun c _ =>
    QED.Integration.LoopParam.quadratic_nonneg_loopParam hA (fun r => ℓ r c)

/-- Scale and determinant dependence of the three-loop scalar radial integral. -/
theorem sd_integrable_radialWick_three {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.PosDef) {V : ℝ} (hV : 0 < V) {d : ℕ} (hd : 6 < d) :
    Integrable (fun ℓ : Fin 3 → Fin 4 → ℝ => ((euclQuad A ℓ + V) ^ d)⁻¹) ∧
      (∫ ℓ : Fin 3 → Fin 4 → ℝ, ((euclQuad A ℓ + V) ^ d)⁻¹) =
        (Real.pi ^ 6 * (Real.Gamma (d - 6) / Real.Gamma d)) *
          (A.det ^ 2)⁻¹ * (V ^ (d - 6))⁻¹ := by
  let B := sdWickBlock A
  have hB := sd_wickBlock_posDef hA
  have hs : (12 : ℝ) / 2 < (d : ℂ).re := by
    rw [natCast_re]
    norm_num
    exact_mod_cast hd
  have hw : (V : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hV
  let F (z : Fin 12 → ℝ) := (((z ⬝ᵥ B *ᵥ z : ℝ) : ℂ) + (V : ℂ)) ^ (-(d : ℂ))
  have hi : Integrable F := integrable_dotProduct_mulVec_add_cpow_loopWick hB hw hs
  have hf (z : Fin 12 → ℝ) : (F z).re = ((euclQuad A (sdWickFlat z) + V) ^ d)⁻¹ := by
    simp only [F, B, cpow_neg, cpow_natCast, ← ofReal_add, ← ofReal_pow, ← ofReal_inv, ofReal_re,
      sd_wickFlat_quad]
  rw [← sd_wickFlat_measurePreserving.integrable_comp_emb sdWickFlat.measurableEmbedding,
    ← sd_wickFlat_measurePreserving.integral_comp']
  change Integrable (fun z => ((euclQuad A (sdWickFlat z) + V) ^ d)⁻¹) ∧
    (∫ z, ((euclQuad A (sdWickFlat z) + V) ^ d)⁻¹) = _
  simp_rw [← hf]
  have hr := Complex.reCLM.integrable_comp hi
  refine ⟨hr, ?_⟩
  change (∫ z, Complex.reCLM (F z)) = _
  rw [Complex.reCLM.integral_comp_comm (φ := F) hi]
  change (∫ z, F z).re = _
  unfold F
  rw [integral_dotProduct_mulVec_add_cpow_loopWick hB hw hs]
  have hroot : Real.sqrt (sdWickBlock A).det = A.det ^ 2 := by
    rw [sd_wickBlock_det, show (4 : ℕ) = 2 * 2 by decide, pow_mul,
      Real.sqrt_sq (sq_nonneg _)]
  have hsix : ((12 : ℕ) : ℂ) / 2 = 6 := by norm_num
  have hn : (6 : ℕ) ≤ d := Nat.le_of_lt hd
  rw [hsix, hroot,
    show (6 : ℂ) - (d : ℂ) = -((d - 6 : ℕ) : ℂ) by
      push_cast [Nat.cast_sub hn]
      ring,
    cpow_neg, cpow_natCast]
  rw [show (d : ℂ) - (6 : ℂ) = (((d : ℝ) - 6 : ℝ) : ℂ) by push_cast; rfl,
    show (d : ℂ) = ((d : ℝ) : ℂ) by simp]
  simp only [cpow_ofNat, Gamma_ofReal, ← ofReal_pow, ← ofReal_inv, ← ofReal_div,
    ← ofReal_mul, ofReal_re]

private theorem sd_sq_dotProduct_matrix_le {L : ℕ} {A : Matrix (Fin L) (Fin L) ℝ}
    (hA : A.PosDef) (r x : Fin L → ℝ) :
    (r ⬝ᵥ x) ^ 2 ≤ (r ⬝ᵥ A⁻¹ *ᵥ r) * (x ⬝ᵥ A *ᵥ x) := by
  let y := A⁻¹ *ᵥ r
  have hy : A *ᵥ y = r := by
    change A *ᵥ (A⁻¹ *ᵥ r) = r
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),
      one_mulVec]
  have hsym (s t : Fin L → ℝ) : s ⬝ᵥ A *ᵥ t = t ⬝ᵥ A *ᵥ s := by
    have hs : A.IsSymm := by
      rw [Matrix.IsSymm, ← conjTranspose_eq_transpose_of_trivial]
      exact hA.isHermitian.eq
    exact hs.dotProduct_mulVec_comm
  have hquad (t : ℝ) : 0 ≤ (y ⬝ᵥ A *ᵥ y) * (t * t) + (2 * (r ⬝ᵥ x)) * t +
      (x ⬝ᵥ A *ᵥ x) := by
    have hn := QED.Integration.LoopParam.quadratic_nonneg_loopParam hA (t • y + x)
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul] at hn
    rw [hsym y x, hy, dotProduct_comm x r] at hn
    rw [hy]
    linarith only [hn]
  have hdisc := discrim_le_zero hquad
  rw [discrim, hy, dotProduct_comm y r] at hdisc
  nlinarith only [hdisc]

/-- Metric Cauchy–Schwarz bounds any centered line component by its row variance
and the joint Wick quadratic form. -/
theorem sd_abs_wickLine_le {L : ℕ} {A : Matrix (Fin L) (Fin L) ℝ}
    (hA : A.PosDef) (r : Fin L → ℝ) (ℓ : Fin L → Fin 4 → ℝ) (c : Fin 4) :
    |∑ i, r i * ℓ i c| ≤ Real.sqrt (r ⬝ᵥ A⁻¹ *ᵥ r) * Real.sqrt (euclQuad A ℓ) := by
  have hr := QED.Integration.LoopParam.quadratic_nonneg_loopParam hA.inv r
  rw [← Real.sqrt_mul hr]
  apply Real.abs_le_sqrt
  refine (sd_sq_dotProduct_matrix_le hA r (fun i => ℓ i c)).trans ?_
  apply mul_le_mul_of_nonneg_left _ hr
  rw [sd_wickQuad_columns]
  exact Finset.single_le_sum
    (f := fun b : Fin 4 => (fun i => ℓ i b) ⬝ᵥ A *ᵥ (fun i => ℓ i b))
    (fun b _ => QED.Integration.LoopParam.quadratic_nonneg_loopParam hA (fun i => ℓ i b))
    (Finset.mem_univ c)

/-- A product of an even number of centered factors gives the corresponding integer
loss of radial decay, with one square root of the row variance per factor. -/
theorem sd_even_wickProduct_le {L k p : ℕ} {A : Matrix (Fin L) (Fin L) ℝ}
    (hA : A.PosDef) {V : ℝ} (hV : 0 < V) (hk : k ≤ p)
    (r : Fin (2 * k) → Fin L → ℝ) (c : Fin (2 * k) → Fin 4) (ℓ : Fin L → Fin 4 → ℝ) :
    (∏ j, |∑ i, r j i * ℓ i (c j)|) * ((euclQuad A ℓ + V) ^ p)⁻¹ ≤
      (∏ j, Real.sqrt (r j ⬝ᵥ A⁻¹ *ᵥ r j)) * ((euclQuad A ℓ + V) ^ (p - k))⁻¹ := by
  let Q := euclQuad A ℓ
  let C := ∏ j, Real.sqrt (r j ⬝ᵥ A⁻¹ *ᵥ r j)
  have hQ : 0 ≤ Q := sd_euclQuad_nonneg_of_posDef hA ℓ
  have hC : 0 ≤ C := Finset.prod_nonneg fun j _ => Real.sqrt_nonneg _
  have hD : 0 < Q + V := add_pos_of_nonneg_of_pos hQ hV
  have hprod :
      (∏ j, |∑ i, r j i * ℓ i (c j)|) ≤ C * Q ^ k := by
    calc
      _ ≤ ∏ j, Real.sqrt (r j ⬝ᵥ A⁻¹ *ᵥ r j) * Real.sqrt Q := by
        refine Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) ?_
        exact fun j _ => sd_abs_wickLine_le hA (r j) ℓ _
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          pow_mul, Real.sq_sqrt hQ]
  change _ * ((Q + V) ^ p)⁻¹ ≤ C * ((Q + V) ^ (p - k))⁻¹
  calc
    _ ≤ (C * Q ^ k) * ((Q + V) ^ p)⁻¹ :=
      mul_le_mul_of_nonneg_right hprod (inv_nonneg.mpr (pow_nonneg hD.le _))
    _ ≤ (C * (Q + V) ^ k) * ((Q + V) ^ p)⁻¹ := by
      gcongr
      exact le_add_of_nonneg_right hV.le
    _ = _ := by
      have hh : (Q + V) ^ p = (Q + V) ^ k * (Q + V) ^ (p - k) := by
        rw [← pow_add, Nat.add_sub_of_le hk]
      rw [hh, mul_inv, mul_assoc C, ← mul_assoc ((Q + V) ^ k), mul_inv_cancel₀
        (pow_ne_zero _ hD.ne'), one_mul]

end QED.ChainProof.SetDWard

end
