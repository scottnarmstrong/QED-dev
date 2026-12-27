/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussSmooth
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# A change of the momenta

A `Change` of two forms `E`, `E'` expresses the quadratic forms of the variables of `E` by those of
`E'` after a linear change `M` of the momenta. It fixes the external momentum up to the sign and
has determinant `± 1` on the loop momenta. On the lines it is a bijection.

* `schur_congr`: the Schur complement does not change under `M`;
* `Change.gauss_eq`: `gauss` of `E` is `gauss` of `E'` at linear forms, times an exponential;
* `Change.isVal`, `Change.val_eq`: **the change of routing**. The value of a label of `E` is a
  combination of values of `E'`: each numerator of `E` is replaced by a linear form in the variables
  of `E'` and a constant. The symmetries are the case `E' = E`.
-/

@[expose] public section

open Matrix Set QED.DimReg.Sector QED.DimReg.DilVal QED.DimReg.F3cJet QED.DimReg.ThreeLoop

namespace QED.DimReg

variable {L : ℕ}

/-- The matrix in blocks for the loop momenta and the external momentum. -/
theorem submatrix_blocks (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) :
    Q.submatrix finSumFinEquiv finSumFinEquiv = fromBlocks (loopBlock Q)
      (of fun i (_ : Fin 1) => Q i.castSucc (Fin.last L))
      (of fun (_ : Fin 1) j => Q (Fin.last L) j.castSucc)
      (of fun _ _ => Q (Fin.last L) (Fin.last L)) := by
  have h1 (i : Fin L) : (finSumFinEquiv (Sum.inl i) : Fin (L + 1)) = i.castSucc := rfl
  have h2 (i : Fin 1) : (finSumFinEquiv (Sum.inr i) : Fin (L + 1)) = Fin.last L := by
    obtain rfl := Subsingleton.elim i 0
    rfl
  ext (i | i) (j | j) <;> simp only [submatrix_apply, h1, h2, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, loopBlock]

theorem det_eq_mul_schur {Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ} (hQ : Q.IsSymm)
    (h : (loopBlock Q).det ≠ 0) : Q.det = (loopBlock Q).det * schur Q := by
  have : Invertible (loopBlock Q) := (loopBlock Q).invertibleOfIsUnitDet h.isUnit
  rw [← det_submatrix_equiv_self finSumFinEquiv Q, submatrix_blocks, det_fromBlocks₁₁,
    det_fin_one, invOf_eq_nonsing_inv]
  congr 1
  simp only [Matrix.sub_apply, of_apply, schur, Matrix.mul_assoc, Matrix.mul_apply, dotProduct,
    mulVec, hQ.apply (Fin.last L)]

theorem det_eq_mul_last {M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ}
    (hM : ∀ j : Fin L, M (Fin.last L) j.castSucc = 0) :
    M.det = (loopBlock M).det * M (Fin.last L) (Fin.last L) := by
  have h0 : (of fun (_ : Fin 1) (j : Fin L) => M (Fin.last L) j.castSucc) = 0 := by
    ext i j
    exact hM j
  rw [← det_submatrix_equiv_self finSumFinEquiv M, submatrix_blocks, h0, det_fromBlocks_zero₂₁,
    det_fin_one]
  rfl

theorem loopBlock_congr {M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ}
    (hM : ∀ j : Fin L, M (Fin.last L) j.castSucc = 0) (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) :
    loopBlock (Mᵀ * Q * M) = (loopBlock M)ᵀ * loopBlock Q * loopBlock M := by
  ext i j
  simp [loopBlock, Matrix.mul_apply, Fin.sum_univ_castSucc, hM]

/-- **The Schur complement** does not change under a change of the momenta that fixes the external
momentum up to the sign. -/
theorem schur_congr {M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ}
    (hM : ∀ j : Fin L, M (Fin.last L) j.castSucc = 0) (h1 : M (Fin.last L) (Fin.last L) ^ 2 = 1)
    (hd : (loopBlock M).det ≠ 0) {Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ} (hQ : Q.IsSymm)
    (h : (loopBlock Q).det ≠ 0) : schur (Mᵀ * Q * M) = schur Q := by
  have hb : (loopBlock (Mᵀ * Q * M)).det = (loopBlock M).det ^ 2 * (loopBlock Q).det := by
    rw [loopBlock_congr hM, det_mul, det_mul, det_transpose]
    ring
  have h2 : (loopBlock (Mᵀ * Q * M)).det ≠ 0 := by
    rw [hb]; exact mul_ne_zero (pow_ne_zero 2 hd) h
  have hs : (Mᵀ * Q * M).IsSymm := by
    simp [IsSymm, transpose_mul, hQ.eq, Matrix.mul_assoc]
  have h3 := det_eq_mul_schur hs h2
  rw [det_mul, det_mul, det_transpose, det_eq_mul_schur hQ h, det_eq_mul_last hM, hb] at h3
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hd) h) ?_
  linear_combination -h3 + (loopBlock M).det ^ 2 * (loopBlock Q).det * schur Q * h1

theorem loopBlock_add_ext (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) (c : ℝ) :
    loopBlock (Q + c • extSq L) = loopBlock Q := by
  ext i j
  simp [loopBlock, extSq, (Fin.castSucc_lt_last _).ne']

theorem schur_add_ext (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) (c : ℝ) :
    schur (Q + c • extSq L) = schur Q + c := by
  have h (i : Fin L) : (Q + c • extSq L) i.castSucc (Fin.last L) = Q i.castSucc (Fin.last L) := by
    simp [extSq, (Fin.castSucc_lt_last _).ne']
  simp only [schur, loopBlock_add_ext, h]
  simp [extSq]
  ring

namespace GaussForm

variable {K K' N : ℕ}

/-- **A linear change of the variables** that comes from a change `M` of the momenta. -/
structure Change (E : GaussForm L K) (E' : GaussForm L K') (g : Fin N ↪ Fin K)
    (g' : Fin N ↪ Fin K') (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) (Λ : Fin K → Fin K' → ℝ)
    (e m : Fin K → ℝ) : Prop where
  last : ∀ j : Fin L, M (Fin.last L) j.castSucc = 0
  ext : M (Fin.last L) (Fin.last L) ^ 2 = 1
  det : |(loopBlock M).det| = 1
  form : ∀ h, E.B h = Mᵀ * (∑ b, Λ h b • E'.B b) * M + e h • extSq L
  mass : ∀ h, E.m h = ∑ b, Λ h b * E'.m b + m h
  face : ∀ i b, Λ (g i) b = if b = g' i then 1 else 0
  faceE : ∀ i, e (g i) = 0
  faceM : ∀ i, m (g i) = 0

/-- The linear form of a numerator, with its constant. -/
noncomputable def changeForm (Λ : Fin K → Fin K' → ℝ) (w : Fin K → ℝ) (b : Fin K) :
    MvPolynomial (Fin K') ℝ :=
  ∑ a, MvPolynomial.C (Λ b a) * MvPolynomial.X a + MvPolynomial.C (w b)

namespace Change

variable {E : GaussForm L K} {E' : GaussForm L K'} {g : Fin N ↪ Fin K} {g' : Fin N ↪ Fin K'}
  {M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ} {Λ : Fin K → Fin K' → ℝ} {e m : Fin K → ℝ}
  {d s : ℝ}

theorem Q_eq (C : Change E E' g g' M Λ e m) (y : Fin K → ℝ) :
    E.Q y = Mᵀ * E'.Q (fun a => ∑ b, y b * Λ b a) * M + (∑ b, y b * e b) • extSq L := by
  have h1 : E'.Q (fun a => ∑ b, y b * Λ b a) = ∑ h, y h • ∑ b, Λ h b • E'.B b := by
    simp only [Q, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  rw [h1, Q]
  simp only [C.form, smul_add, Finset.sum_add_distrib, Finset.sum_smul, smul_smul,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- **`gauss` under a change of the momenta.** -/
theorem gauss_eq (C : Change E E' g g' M Λ e m) (hs : ∀ h, (E'.B h).IsSymm) (hd : 0 < d)
    (y : Fin K → ℝ) : E.gauss d s y = Real.exp (-∑ b, y b * (s * e b + m b)) *
      E'.gauss d s fun a => ∑ b, y b * Λ b a := by
  set y' : Fin K' → ℝ := fun a => ∑ b, y b * Λ b a
  have h0 : (loopBlock M).det ≠ 0 := fun h => by
    have := C.det
    rw [h, abs_zero] at this
    exact zero_ne_one this
  have h2 : (loopBlock M).det ^ 2 = 1 := by rw [← sq_abs, C.det, one_pow]
  have hdet : (loopBlock (E.Q y)).det = (loopBlock (E'.Q y')).det := by
    rw [C.Q_eq, loopBlock_add_ext, loopBlock_congr C.last, det_mul, det_mul, det_transpose]
    linear_combination (loopBlock (E'.Q y')).det * h2
  rw [gauss, gauss, hdet]
  by_cases h : (loopBlock (E'.Q y')).det = 0
  · rw [h, Real.zero_rpow (by linarith), zero_mul, zero_mul, mul_zero]
  have hQ : (E'.Q y').IsSymm := by
    ext i j
    simp only [Q, transpose_apply, Matrix.sum_apply, Matrix.smul_apply]
    exact Finset.sum_congr rfl fun b _ => by rw [(hs b).apply]
  have hm : ∑ h, y h * E.m h = ∑ a, y' a * E'.m a + ∑ b, y b * m b := by
    simp only [C.mass, mul_add, Finset.sum_add_distrib, y', Finset.sum_mul, Finset.mul_sum,
      ← mul_assoc]
    rw [Finset.sum_comm]
  rw [C.Q_eq, schur_add_ext, schur_congr C.last C.ext h0 hQ h, hm, mul_left_comm,
    ← Real.exp_add]
  congr 2
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  simp only [mul_left_comm s]
  ring

/-- The points of the lines go to the points of the lines. -/
theorem extend (C : Change E E' g g' M Λ e m) (x : Fin N → ℝ) :
    (fun a => ∑ b, mellinZeroExtend g x b * Λ b a) = mellinZeroExtend g' x := by
  classical
  funext a
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map g)) (fun b _ hb => by
    rw [mellinZeroExtend_off _ _ (by simpa using hb), zero_mul]), Finset.sum_map]
  simp only [mellinZeroExtend_apply, C.face, mul_ite, mul_one, mul_zero]
  by_cases ha : a ∈ range g'
  · obtain ⟨i, rfl⟩ := ha
    simp [mellinZeroExtend_apply, g'.injective.eq_iff]
  · rw [mellinZeroExtend_off _ _ ha]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right fun h => ha ⟨i, h.symm⟩

theorem sum_extend (C : Change E E' g g' M Λ e m) (x : Fin N → ℝ) :
    ∑ b, mellinZeroExtend g x b * (s * e b + m b) = 0 := by
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : b ∈ range g
  · obtain ⟨i, rfl⟩ := hb
    rw [C.faceE, C.faceM, mul_zero, add_zero, mul_zero]
  · rw [mellinZeroExtend_off _ _ hb, zero_mul]

open Classical in
/-- The label of the lines in the new variables. -/
noncomputable def lab (g : Fin N ↪ Fin K) (g' : Fin N ↪ Fin K') (n : Fin K → ℤ) (b : Fin K') : ℤ :=
  if h : b ∈ range g' then n (g h.choose) else 0

theorem lab_face (n : Fin K → ℤ) (i : Fin N) : lab g g' n (g' i) = n (g i) := by
  have h : g' i ∈ range g' := ⟨i, rfl⟩
  rw [lab, dite_eq_left h, g'.injective h.choose_spec]

theorem lab_off (n : Fin K → ℤ) {b : Fin K'} (hb : b ∉ range g') : lab g g' n b = 0 :=
  dite_eq_right hb

open Classical in
/-- **The change of routing**: `n'` is the label of the lines, and each numerator becomes a linear
form with a constant. -/
theorem isVal (C : Change E E' g g' M Λ e m) (hd : 0 < d) (hl : E'.Lines g' s)
    (hv : E'.Valued g' d s) {n : Fin K → ℤ} {n' : Fin K' → ℤ} (hf : ∀ i, n' (g' i) = n (g i))
    (h0 : ∀ b ∉ range g', n' b = 0) :
    E.IsVal g d s n (E'.polyVal g' d s n' (∏ b with b ∉ range g,
      changeForm Λ (fun b => s * e b + m b) b ^ (-n b).toNat)) := by
  intro k hk
  set w : Fin K → ℝ := fun b => s * e b + m b
  set q := ∏ b with b ∉ range g, changeForm Λ w b ^ (-n b).toNat
  -- the orders of the derivatives on the lines, in the new variables
  let κ : Fin K' →₀ ℕ := ∑ i, Finsupp.single (g' i) (k (g i))
  have hκ (i : Fin N) : κ (g' i) = k (g i) := by
    simp [κ, Finsupp.finsetSum_apply, Finsupp.single_apply, g'.injective.eq_iff]
  have hκ0 (b : Fin K') (hb : b ∉ range g') : κ b = 0 := by
    simp only [κ, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne fun h => hb ⟨i, h.symm⟩
  have hprod : ∏ b, changeForm Λ w b ^ k b = MvPolynomial.monomial κ 1 * q := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun b => b ∈ range g)]
    congr 1
    · have h1 : Finset.univ.filter (fun b => b ∈ range g) = Finset.univ.map g := by
        ext b; simp
      rw [h1, Finset.prod_map, MvPolynomial.monomial_sum_one]
      refine Finset.prod_congr rfl fun i _ => ?_
      have h2 : changeForm Λ w (g i) = MvPolynomial.X (g' i) := by
        simp [changeForm, w, C.face, C.faceE, C.faceM, ite_mul]
      rw [h2, MvPolynomial.X_pow_eq_monomial]
    · refine Finset.prod_congr rfl fun b hb => ?_
      have := hk.off b (Finset.mem_filter.1 hb).2
      congr 1
      omega
  have hsm := E'.smooth_gauss d s
  -- the density of `E` is a combination of densities of `E'`
  have key : ∀ x ∈ orth (Fin N), ∑ α ∈ q.support, (q.coeff α : ℂ) *
      E'.dens g' d s (fun b => n' b - α b) (fun b => κ b + α b) x = E.dens g d s n k x := by
    intro x hx
    have hx' := hl.mem_dom (mem_orth.1 hx)
    have h1 : (fun y => (E.gauss d s y : ℂ)) = fun y =>
        (Real.exp (-∑ b, y b * w b) : ℂ) * (E'.gauss d s fun a => ∑ b, y b * Λ b a : ℝ) := by
      funext y
      rw [C.gauss_eq hl.symm hd, Complex.ofReal_mul]
    have h2 := hsm.insPow_affine Λ w k (y := mellinZeroExtend g x) (by rwa [C.extend])
    rw [C.extend, C.sum_extend, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul] at h2
    have h3 : insPoly (fun y => (E'.gauss d s y : ℂ)) (mellinZeroExtend g' x)
        (MvPolynomial.monomial κ 1 * q) = ∑ α ∈ q.support, (q.coeff α : ℂ) *
          insPow (fun b => κ b + α b) (fun y => (E'.gauss d s y : ℂ)) (mellinZeroExtend g' x) := by
      conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff q]
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [MvPolynomial.monomial_mul_monomial, one_mul, insPoly_monomial]
      rfl
    have h4 : insPow k (fun y => (E.gauss d s y : ℂ)) (mellinZeroExtend g x) =
        insPoly (fun y => (E'.gauss d s y : ℂ)) (mellinZeroExtend g' x)
          (∏ b, changeForm Λ w b ^ k b) := by
      rw [h1]; exact h2
    rw [dens, h4, hprod, h3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have h5 (i : Fin N) : n' (g' i) - α (g' i) + ((κ (g' i) + α (g' i) : ℕ) : ℤ) =
        n (g i) + k (g i) := by
      rw [hf, hκ]; push_cast; ring
    have h6 (i : Fin N) : ((n' (g' i) - α (g' i) : ℤ) : ℂ) + ((κ (g' i) + α (g' i) : ℕ) : ℂ) =
        n (g i) + k (g i) := by
      exact_mod_cast congrArg (Int.cast : ℤ → ℂ) (h5 i)
    simp only [dens, h5, h6]
    ring
  refine HasVal.congr (HasVal.finset_sum _ fun α _ => HasVal.const_mul _ ?_) key
  have hoff : Off g' fun b => n' b - α b := fun b hb => by
    simp only [h0 b hb]; omega
  exact hv.isVal hoff _ ⟨fun i => by
    have h1 := hk.one_le i
    have h2 := hf i
    have h3 := hκ i
    push_cast
    omega, fun b hb => by simp only [h0 b hb, hκ0 b hb]; push_cast; ring⟩

theorem valued (C : Change E E' g g' M Λ e m) (hd : 0 < d) (hl : E'.Lines g' s)
    (hv : E'.Valued g' d s) : E.Valued g d s := fun n _ =>
  ⟨_, C.isVal hd hl hv (n' := lab g g' n) (lab_face n) fun _ => lab_off n⟩

open Classical in
/-- **The change of routing for the values.** -/
theorem val_eq (C : Change E E' g g' M Λ e m) (hd : 0 < d) (hl : E'.Lines g' s)
    (hv : E'.Valued g' d s) {n : Fin K → ℤ} (hn : Off g n) {n' : Fin K' → ℤ}
    (hf : ∀ i, n' (g' i) = n (g i)) (h0 : ∀ b ∉ range g', n' b = 0) :
    E.val g d s n = E'.polyVal g' d s n' (∏ b with b ∉ range g,
      changeForm Λ (fun b => s * e b + m b) b ^ (-n b).toNat) :=
  (C.isVal hd hl hv hf h0).val_eq hn

end Change

end GaussForm

end QED.DimReg
