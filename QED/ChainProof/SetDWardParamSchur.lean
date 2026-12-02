/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardParamGram
public import QED.Integration.LoopParamAlgebra
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Gram minors of the scalar Symanzik remainder -/

public section

open Matrix Finset
open QED.Integration.LoopParam

namespace QED.ChainProof.SetDWard

/-- Adjoin a scalar momentum-offset column for the Schur complement. -/
@[expose] def sdAugmentRows {L n : ℕ} (a : Fin (n + 1) → Fin L → ℝ)
    (b : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin L ⊕ Fin 1) ℝ :=
  Matrix.of fun i => Sum.elim (a i) (fun _ => b i)

/-- The Gram determinant with the offset column gives the completed-square remainder. -/
theorem sd_augmentedGram_det {L n : ℕ} (a : Fin (n + 1) → Fin L → ℝ)
    (b z : Fin (n + 1) → ℝ) (hdet : symanzikU a z ≠ 0) :
    (sdWeightedGram z (sdAugmentRows a b) (sdAugmentRows a b)).det =
      symanzikU a z * remainder a z b := by
  let A := symanzikMatrix a z
  let B : Matrix (Fin L) (Fin 1) ℝ := Matrix.of fun j _ => coefVec a z b j
  let C : Matrix (Fin 1) (Fin L) ℝ := Matrix.of fun _ j => coefVec a z b j
  let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => ∑ i, z i * b i ^ 2
  have hblock : sdWeightedGram z (sdAugmentRows a b) (sdAugmentRows a b) =
      Matrix.fromBlocks A B C D := by
    ext j k
    cases j <;> cases k <;>
      simp only [sdWeightedGram, sdAugmentRows, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
        A, B, C, D, symanzikMatrix, coefVec, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂] <;>
      exact sum_congr rfl fun _ _ => by ring
  let hInvertible : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hdet)
  rw [hblock, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
  congr 1
  rw [Matrix.det_fin_one]
  simp only [D, C, B, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, remainder,
    dotProduct, mulVec, A, mul_sum, sum_mul]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

/-- An inequality on all augmented minors lifts to the scalar remainder. -/
theorem sd_remainder_le_of_minor_sq {L n : ℕ} (a : Fin (n + 1) → Fin L → ℝ)
    (b c z : Fin (n + 1) → ℝ) (hz : ∀ i, 0 ≤ z i) (hU : 0 < symanzikU a z)
    (hminor : ∀ f : (Fin L ⊕ Fin 1) → Fin (n + 1),
      ((sdAugmentRows a b).submatrix f id).det ^ 2 ≤
        ((sdAugmentRows a c).submatrix f id).det ^ 2) :
    remainder a z b ≤ remainder a z c := by
  have h :
      ((Fintype.card (Fin L ⊕ Fin 1)).factorial : ℝ) *
          (sdWeightedGram z (sdAugmentRows a b) (sdAugmentRows a b)).det ≤
        ((Fintype.card (Fin L ⊕ Fin 1)).factorial : ℝ) *
          (sdWeightedGram z (sdAugmentRows a c) (sdAugmentRows a c)).det := by
    simp only [sd_factorial_det_weightedGram, mul_assoc, ← pow_two]
    exact sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hminor f)
      (prod_nonneg fun j _ => hz (f j))
  rw [sd_augmentedGram_det _ _ _ hU.ne', sd_augmentedGram_det _ _ _ hU.ne'] at h
  have hn : 0 < ((Fintype.card (Fin L ⊕ Fin 1)).factorial : ℝ) := by positivity
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left h hn) hU

end QED.ChainProof.SetDWard

end
