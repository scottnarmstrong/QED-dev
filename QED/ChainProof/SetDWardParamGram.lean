/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! # Weighted Gram minors for the set (d) graph -/

public section

open Matrix Finset Equiv

namespace QED.ChainProof.SetDWard

variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J]

/-- The weighted pairings of the columns of two rectangular matrices. -/
@[expose] def sdWeightedGram (w : ι → ℝ) (A B : Matrix ι J ℝ) : Matrix J J ℝ :=
  Matrix.of fun j k => ∑ i, A i j * (w i * B i k)

private theorem sd_det_weightedGram_expand (w : ι → ℝ) (A B : Matrix ι J ℝ) :
    (sdWeightedGram w A B).det =
      ∑ f : J → ι, (∏ j, w (f j)) * (A.submatrix f id).det * ∏ j, B (f j) j := by
  classical
  calc
    _ = ∑ f : J → ι,
        ∑ σ : Perm J, ((Perm.sign σ : ℤ) : ℝ) *
          ∏ j, A (f j) (σ j) * (w (f j) * B (f j) j) := by
      simp only [Matrix.det_apply', sdWeightedGram, Matrix.of_apply, prod_univ_sum, mul_sum,
        Fintype.piFinset_univ]
      rw [sum_comm]
    _ = _ := by
      refine sum_congr rfl fun f _ => ?_
      rw [← Matrix.det_transpose (A.submatrix f id), Matrix.det_apply']
      simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, prod_mul_distrib]
      rw [mul_sum, sum_mul]
      exact sum_congr rfl fun σ _ => by ring

/-- Weighted Cauchy–Binet over all ordered tuples. Each row selection is counted once per
permutation, including the zero minors from repeated rows. -/
theorem sd_factorial_det_weightedGram (w : ι → ℝ) (A B : Matrix ι J ℝ) :
    ((Fintype.card J).factorial : ℝ) * (sdWeightedGram w A B).det =
      ∑ f : J → ι, (∏ j, w (f j)) * (A.submatrix f id).det * (B.submatrix f id).det := by
  classical
  symm
  simp only [Matrix.det_apply' (B.submatrix _ id), Matrix.submatrix_apply, id_eq, mul_sum]
  rw [sum_comm]
  have hσ (σ : Perm J) :
      (∑ f : J → ι, (∏ j, w (f j)) * (A.submatrix f id).det *
        (((Perm.sign σ : ℤ) : ℝ) * ∏ j, B (f (σ j)) j)) =
        (sdWeightedGram w A B).det := by
    rw [sd_det_weightedGram_expand]
    refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl ι)) _ _ fun f => ?_
    have hw : (∏ j, w (f (σ j))) = ∏ j, w (f j) :=
      Fintype.prod_equiv σ _ _ fun _ => rfl
    have hA : (A.submatrix (f ∘ σ) id).det =
        ((Perm.sign σ : ℤ) : ℝ) * (A.submatrix f id).det := by
      simpa only [Matrix.submatrix_submatrix, Function.id_comp] using
        Matrix.det_permute σ (A.submatrix f id)
    change _ = (∏ j, w (f (σ j))) * (A.submatrix (f ∘ σ) id).det * ∏ j, B (f (σ j)) j
    rw [hw, hA]
    ring
  simp only [hσ, sum_const, card_univ, nsmul_eq_mul, Fintype.card_perm]

end QED.ChainProof.SetDWard

end
