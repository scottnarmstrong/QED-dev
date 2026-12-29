/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.ProperTime.Layout
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
# Minors of the Gaussian form

* `Layout.six_mul_det_mul_invForm`: the determinant times the inverse form of two gaps is a sum over
  three further slots, with a product of two minors. This is the formula of Cauchy and Binet. The
  terms can cancel, but for one gap taken twice they are squares.
* `Layout.half_relTime_le_exponent`: a long gap makes the exponent large.
-/

@[expose] public section

open QED.DimReg.DilVal Matrix

namespace QED.FourLoop.ProperTime

noncomputable section

/-- The axis terms form the positive diagonal part of the layout matrix. -/
theorem layout_matrix_split (L : Layout) (t : Times) (u : L.GapVars) :
    L.gram t u = diagonal t + ∑ j, u j • vecMulVec (L.gapVec j) (L.gapVec j) := by
  classical
  rw [Layout.gram, Fintype.sum_sum_type]
  congr 1
  calc
    (∑ i : Photon, t i • vecMulVec (Layout.axis i) (Layout.axis i)) =
        ∑ i : Photon, Matrix.single i i (t i) := by
      apply Finset.sum_congr rfl
      intro i _
      ext a b
      by_cases ha : a = i <;> by_cases hb : b = i <;>
        simp_all [Layout.axis, vecMulVec_apply, Matrix.single, eq_comm]
    _ = diagonal t := Matrix.sum_single_eq_diagonal t

/-- The remaining rank-one terms are positive semidefinite. -/
theorem layout_matrix_posDef (L : Layout) {t : Times} {u : L.GapVars}
    (ht : t ∈ orth Photon) (hu : u ∈ orth (Fin L.gapCount)) : (L.gram t u).PosDef := by
  rw [layout_matrix_split]
  apply (PosDef.diagonal (mem_orth.mp ht)).add_posSemidef
  apply posSemidef_sum
  intro j _
  exact (by simpa using posSemidef_vecMulVec_self_star (L.gapVec j) :
    (vecMulVec (L.gapVec j) (L.gapVec j)).PosSemidef).smul (mem_orth.mp hu j).le

section CauchyBinet

variable {n S : Type*} [Fintype n] [DecidableEq n] [Fintype S]

/-- Expanding each column of a matrix product gives a sum over ordered choices. -/
private theorem det_mul_expand (X : Matrix n S ℝ) (Y : Matrix S n ℝ) :
    (X * Y).det = ∑ J : n → S, (X.submatrix id J).det * ∏ i, Y (J i) i := by
  calc
    (X * Y).det = ∑ J : n → S, ∑ σ : Equiv.Perm n,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, X (σ i) (J i) * Y (J i) i := by
      simp only [det_apply', mul_apply, Fintype.prod_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro J _
      rw [det_apply', Finset.sum_mul]
      simp only [Finset.prod_mul_distrib, submatrix_apply, id_eq, mul_assoc]

/-- Expanding the second minor and reindexing the choices gives one copy per permutation. -/
theorem det_mul_all_maps (X : Matrix n S ℝ) (Y : Matrix S n ℝ) :
    (Fintype.card (Equiv.Perm n) : ℝ) * (X * Y).det =
      ∑ J : n → S, (X.submatrix id J).det * (Y.submatrix J id).det := by
  calc
    _ = ∑ _σ : Equiv.Perm n, (X * Y).det := by simp
    _ = ∑ σ : Equiv.Perm n, ∑ J : n → S,
        (X.submatrix id J).det * (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, Y (J (σ i)) i) := by
      apply Finset.sum_congr rfl
      intro σ _
      calc
        (X * Y).det = ∑ J : n → S,
            (X.submatrix id (J ∘ σ)).det * ∏ i, Y (J (σ i)) i := by
          rw [det_mul_expand]
          exact (Equiv.sum_comp (Equiv.arrowCongr σ.symm (Equiv.refl S))
            (fun J : n → S => (X.submatrix id J).det * ∏ i, Y (J i) i)).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro J _
          change ((X.submatrix id J).submatrix id σ).det * _ = _
          rw [det_permute']
          ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro J _
      simp only [det_apply', Finset.mul_sum, submatrix_apply, id_eq]

end CauchyBinet

/-- The three selected rows with coordinate `i` omitted. -/
private def minorRows {S : Type*} (v : S → Times) (J : Fin 3 → S) (i : Photon) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun p q => v (J p) (i.succAbove q)

/-- The coefficient of coordinate `i` in the expansion along the first row. -/
private def signedMinor {S : Type*} (v : S → Times) (J : Fin 3 → S) (i : Photon) : ℝ :=
  (-1) ^ (i : ℕ) * (minorRows v J i).det

/-- Laplace expansion writes a determinant with a prescribed first row as a dot product. -/
private theorem marked_det_dot {S : Type*} (v : S → Times) (J : Fin 3 → S) (x : Times) :
    (Matrix.of (Fin.cons x (v ∘ J)) : Matrix Photon Photon ℝ).det = x ⬝ᵥ signedMinor v J := by
  rw [det_succ_row_zero, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  change (-1) ^ (i : ℕ) * x i * (minorRows v J i).det = x i * signedMinor v J i
  unfold signedMinor
  ring

/-- Each three-dimensional minor of the Gram matrix has an ordered Cauchy–Binet sum. -/
private theorem gram_submatrix {S : Type*} [Fintype S] (w : S → ℝ) (v : S → Times) (i k : Photon) :
    6 * ((∑ a, w a • vecMulVec (v a) (v a) : Matrix Photon Photon ℝ).submatrix
      k.succAbove i.succAbove).det =
      ∑ J : Fin 3 → S, (∏ p, w (J p)) * (minorRows v J k).det * (minorRows v J i).det := by
  classical
  let X : Matrix (Fin 3) S ℝ := Matrix.of fun p a => w a * v a (k.succAbove p)
  let Y : Matrix S (Fin 3) ℝ := Matrix.of fun a q => v a (i.succAbove q)
  have hmat : (∑ a, w a • vecMulVec (v a) (v a) : Matrix Photon Photon ℝ).submatrix
      k.succAbove i.succAbove = X * Y := by
    ext p q
    simp [X, Y, mul_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, mul_assoc]
  have hcard : (Fintype.card (Equiv.Perm (Fin 3)) : ℝ) = 6 := by
    norm_num [Fintype.card_perm, Nat.factorial]
  rw [hmat, ← hcard, det_mul_all_maps]
  apply Finset.sum_congr rfl
  intro J _
  have hdet : (X.submatrix id J).det = (∏ p, w (J p)) * (minorRows v J k).det := by
    rw [← det_transpose (X.submatrix id J)]
    exact det_mul_column (fun p => w (J p)) (minorRows v J k)
  rw [hdet]
  rfl

/-- The signed minors give a rank-one expansion of six times the adjugate. -/
private theorem gram_adjugate {S : Type*} [Fintype S] (w : S → ℝ) (v : S → Times) :
    (6 : ℝ) • (∑ a, w a • vecMulVec (v a) (v a) : Matrix Photon Photon ℝ).adjugate =
      ∑ J : Fin 3 → S, (∏ p, w (J p)) • vecMulVec (signedMinor v J) (signedMinor v J) := by
  classical
  ext i k
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, vecMulVec_apply]
  rw [adjugate_fin_succ_eq_det_submatrix, pow_add]
  calc
    _ = ((-1 : ℝ) ^ (k : ℕ) * (-1) ^ (i : ℕ)) *
        (6 * ((∑ a, w a • vecMulVec (v a) (v a) : Matrix Photon Photon ℝ).submatrix
          k.succAbove i.succAbove).det) := by ring
    _ = _ := by
      rw [gram_submatrix, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro J _
      unfold signedMinor
      ring

/-- Contracting the adjugate expansion with the two rows yields polarized Cauchy–Binet. -/
theorem Layout.six_mul_det_mul_invForm (L : Layout) {t : Times} (ht : t ∈ orth Photon)
    {u : L.GapVars} (hu : u ∈ orth (Fin L.gapCount)) (j k : Fin L.gapCount) :
    6 * (L.gram t u).det * L.invForm t u (L.gapVec j) (L.gapVec k) =
      ∑ J : Fin 3 → L.Slot, (∏ i, L.slotWeight t u (J i)) * L.minor J j * L.minor J k := by
  have hinv : (L.gram t u).det • (L.gram t u)⁻¹ = (L.gram t u).adjugate := by
    have hA := layout_matrix_posDef L ht hu
    rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_smul,
      mul_inv_cancel₀ hA.det_pos.ne', one_smul]
  have hgram : (6 : ℝ) • (L.gram t u).adjugate =
      ∑ J : Fin 3 → L.Slot, (∏ p, L.slotWeight t u (J p)) •
        vecMulVec (signedMinor L.slotVec J) (signedMinor L.slotVec J) :=
    gram_adjugate (L.slotWeight t u) L.slotVec
  calc
    _ = L.gapVec j ⬝ᵥ (((6 : ℝ) • (L.gram t u).adjugate) *ᵥ L.gapVec k) := by
      rw [← hinv]
      simp only [Layout.invForm, smul_mulVec, dotProduct_smul, smul_eq_mul]
      ring
    _ = _ := by
      rw [hgram, sum_mulVec, dotProduct_sum]
      apply Finset.sum_congr rfl
      intro J _
      rw [smul_mulVec, dotProduct_smul, dotProduct_mulVec, vecMul_vecMulVec, smul_dotProduct,
        dotProduct_comm (signedMinor L.slotVec J) (L.gapVec k), ← marked_det_dot, ← marked_det_dot]
      simp only [Layout.minor, smul_eq_mul, mul_assoc]

/-- A diagonal entry is the axis weight plus the corresponding source coordinate. -/
private theorem layout_diag (L : Layout) (t : Times) (u : L.GapVars) (i : Photon) :
    L.gram t u i i = t i + L.source u i := by
  classical
  rw [layout_matrix_split]
  simp only [Matrix.add_apply, diagonal_apply_eq, Matrix.sum_apply, Layout.source,
    Finset.sum_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, vecMulVec_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i ∈ L.active j <;> simp [Layout.gapVec, h]

/-- Every active gap contributes its full weight to the source coordinate. -/
private theorem weight_le_layout_source (L : Layout) {u : L.GapVars}
    (hu : u ∈ orth (Fin L.gapCount)) {j : Fin L.gapCount} {i : Photon} (hi : i ∈ L.active j) :
    u j ≤ L.source u i := by
  classical
  simp only [Layout.source, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hrow (k : Fin L.gapCount) : 0 ≤ L.gapVec k i := by
    by_cases hk : i ∈ L.active k <;> simp [Layout.gapVec, hk]
  simpa [Layout.gapVec, hi] using
    (Finset.single_le_sum (s := Finset.univ) (f := fun k => u k * L.gapVec k i)
      (fun k _ => mul_nonneg (mem_orth.mp hu k).le (hrow k)) (Finset.mem_univ j))

/-- Matrix Cauchy–Schwarz bounds the source using any individual coordinate. -/
private theorem source_sq_le_quadratic (L : Layout) {t : Times} {u : L.GapVars}
    (hA : (L.gram t u).PosDef) (i : Photon) :
    L.source u i * L.source u i ≤ (t i + L.source u i) * L.exponent t u := by
  have hsolve : L.gram t u *ᵥ ((L.gram t u)⁻¹ *ᵥ L.source u) = L.source u := by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hA.isUnit), one_mulVec]
  rw [Layout.exponent, Layout.invForm, dotProduct_comm (L.source u) (_ *ᵥ L.source u)]
  simpa [hsolve, mulVec_single_one, layout_diag] using
    (hA.star_dotProduct_mulVec_mul_le (Pi.single i 1) ((L.gram t u)⁻¹ *ᵥ L.source u))

/-- The shortest active axis yields the lower bound with factor one half. -/
theorem Layout.half_relTime_le_exponent (L : Layout) {t : Times} (ht : t ∈ orth Photon)
    {u : L.GapVars} (hu : u ∈ orth (Fin L.gapCount)) (j : Fin L.gapCount)
    (hv : 1 ≤ L.relTime t u j) : L.relTime t u j / 2 ≤ L.exponent t u := by
  unfold Layout.relTime at hv ⊢
  obtain ⟨i, hi, hlen, _⟩ := Layout.exists_gapLength_eq_sqrt t j
  set M : ℝ := max 1 (L.gapLength t j)
  set B : ℝ := L.source u i
  have hM : 1 ≤ M := le_max_left _ _
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hweight : M ≤ u j := by simpa only [one_mul] using (le_div_iff₀ hMpos).mp hv
  have hsource : u j ≤ B := weight_le_layout_source L hu hi
  have hB : 0 < B := (mem_orth.mp hu j).trans_le hsource
  have htM : t i ≤ M * M := by
    rw [← Real.mul_self_sqrt (mem_orth.mp ht i).le]
    exact mul_self_le_mul_self (Real.sqrt_nonneg _) (hlen ▸ le_max_right 1 (L.gapLength t j))
  have hdiag : t i + B ≤ (M * 2) * B := by
    have htB := htM.trans (mul_le_mul_of_nonneg_left (hweight.trans hsource) hMpos.le)
    have hMB : B ≤ M * B := by simpa using mul_le_mul_of_nonneg_right hM hB.le
    linarith
  have hA := layout_matrix_posDef L ht hu
  have hQ : 0 ≤ L.exponent t u := by
    simpa [Layout.exponent,
        Layout.invForm] using hA.inv.posSemidef.dotProduct_mulVec_nonneg (L.source u)
  rw [div_div]
  apply (div_le_iff₀ (show 0 < M * 2 by positivity)).2
  refine hsource.trans (le_of_mul_le_mul_right ?_ hB)
  calc
    B * B ≤ (t i + B) * L.exponent t u := source_sq_le_quadratic L hA i
    _ ≤ ((M * 2) * B) * L.exponent t u := mul_le_mul_of_nonneg_right hdiag hQ
    _ = (L.exponent t u * (M * 2)) * B := by ring

end

end QED.FourLoop.ProperTime

end
