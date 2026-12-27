/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GramSmooth
public import QED.DimReg.GaussChange

/-!
# A change of the momenta, with several external momenta

A `Change` of two forms `E`, `E'` expresses the quadratic forms of the variables of `E` by those of
`E'` after a linear change `M` of the momenta. It maps the external momenta to linear combinations
of the external momenta, with the matrix `M.toBlocks₂₂`, and it has determinant `± 1` on the loop
momenta. On the lines it is a bijection.

* `schurExt_congr`: the quadratic form of the external momenta under `M`;
* `Change.gauss_eq`: `gauss` of `E` at the scalar products `G` is `gauss` of `E'` at the scalar
  products `M.toBlocks₂₂ * G * M.toBlocks₂₂ᵀ` and at linear forms, times an exponential;
* `Change.isVal`, `Change.val_eq`: **the change of routing**. The value of a label of `E` is a
  combination of values of `E'`: each numerator of `E` is replaced by a linear form in the
  variables of `E'` and a constant. The symmetries are the case `E' = E`; an exchange of two
  external momenta exchanges the rows and the columns of `G`.
-/

@[expose] public section

open Matrix Set QED.DimReg.Sector QED.DimReg.DilVal QED.DimReg.F3cJet QED.DimReg.ThreeLoop
open QED.DimReg.GaussForm (Off Lift exists_lift changeForm)
open QED.DimReg.GaussForm.Change (lab lab_face lab_off)

namespace QED.DimReg

variable {L X : ℕ}

/-- The quadratic form `P` of the external momenta alone. -/
def corner (L : ℕ) {X : ℕ} (P : Matrix (Fin X) (Fin X) ℝ) :
    Matrix (Fin L ⊕ Fin X) (Fin L ⊕ Fin X) ℝ := fromBlocks 0 0 0 P

theorem corner_sum {ι : Type*} (T : Finset ι) (y : ι → ℝ) (e : ι → Matrix (Fin X) (Fin X) ℝ) :
    ∑ b ∈ T, y b • corner L (e b) = corner L (∑ b ∈ T, y b • e b) := by
  ext (i | i) (j | j) <;> simp [corner, Matrix.sum_apply]

theorem toBlocks₁₁_congr {M : Matrix (Fin L ⊕ Fin X) (Fin L ⊕ Fin X) ℝ} (hM : M.toBlocks₂₁ = 0)
    (Q : Matrix (Fin L ⊕ Fin X) (Fin L ⊕ Fin X) ℝ) :
    (Mᵀ * Q * M).toBlocks₁₁ = M.toBlocks₁₁ᵀ * Q.toBlocks₁₁ * M.toBlocks₁₁ := by
  rw [← fromBlocks_toBlocks M, ← fromBlocks_toBlocks Q, hM]
  simp [fromBlocks_transpose, fromBlocks_multiply]

/-- **The form of the external momenta** under a change of the momenta which maps the external
momenta to combinations of the external momenta. -/
theorem schurExt_congr {M : Matrix (Fin L ⊕ Fin X) (Fin L ⊕ Fin X) ℝ} (hM : M.toBlocks₂₁ = 0)
    (hd : M.toBlocks₁₁.det ≠ 0) {Q : Matrix (Fin L ⊕ Fin X) (Fin L ⊕ Fin X) ℝ}
    (h : Q.toBlocks₁₁.det ≠ 0) :
    schurExt (Mᵀ * Q * M) = M.toBlocks₂₂ᵀ * schurExt Q * M.toBlocks₂₂ := by
  obtain ⟨a, b, r, rfl⟩ : ∃ a b r, M = fromBlocks a b 0 r :=
    ⟨_, _, _, by rw [← hM, fromBlocks_toBlocks]⟩
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, Q = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks Q).symm⟩
  simp only [toBlocks_fromBlocks₁₁] at hd h
  have ha : a * a⁻¹ = 1 := mul_nonsing_inv a hd.isUnit
  have hA : A * A⁻¹ = 1 := mul_nonsing_inv A h.isUnit
  have hA' : A⁻¹ * A = 1 := nonsing_inv_mul A h.isUnit
  have ha' : aᵀ⁻¹ * aᵀ = 1 := by rw [← transpose_nonsing_inv, ← transpose_mul, ha, transpose_one]
  have e1 (Z : Matrix (Fin L) (Fin X) ℝ) : a * (a⁻¹ * (A⁻¹ * (aᵀ⁻¹ * (aᵀ * Z)))) = A⁻¹ * Z := by
    rw [← Matrix.mul_assoc aᵀ⁻¹, ha', Matrix.one_mul, ← Matrix.mul_assoc a, ha, Matrix.one_mul]
  have e2 (Z : Matrix (Fin L) (Fin X) ℝ) : A * (A⁻¹ * Z) = Z := by
    rw [← Matrix.mul_assoc, hA, Matrix.one_mul]
  have e3 (Z : Matrix (Fin L) (Fin X) ℝ) : A⁻¹ * (A * Z) = Z := by
    rw [← Matrix.mul_assoc, hA', Matrix.one_mul]
  simp only [schurExt, fromBlocks_transpose, fromBlocks_multiply, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, transpose_zero,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.mul_inv_rev, Matrix.mul_assoc,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, e1, e2, e3]
  abel

theorem toBlocks₁₁_add_corner (Q : Matrix (Fin L ⊕ Fin X) (Fin L ⊕ Fin X) ℝ)
    (P : Matrix (Fin X) (Fin X) ℝ) : (Q + corner L P).toBlocks₁₁ = Q.toBlocks₁₁ := by
  ext i j
  simp [corner, toBlocks₁₁]

theorem schurExt_add_corner (Q : Matrix (Fin L ⊕ Fin X) (Fin L ⊕ Fin X) ℝ)
    (P : Matrix (Fin X) (Fin X) ℝ) : schurExt (Q + corner L P) = schurExt Q + P := by
  have h1 : (Q + corner L P).toBlocks₁₂ = Q.toBlocks₁₂ := by
    ext i j
    simp [corner, toBlocks₁₂]
  have h2 : (Q + corner L P).toBlocks₂₁ = Q.toBlocks₂₁ := by
    ext i j
    simp [corner, toBlocks₂₁]
  have h3 : (Q + corner L P).toBlocks₂₂ = Q.toBlocks₂₂ + P := by
    ext i j
    simp [corner, toBlocks₂₂]
  rw [schurExt, schurExt, toBlocks₁₁_add_corner, h1, h2, h3]
  abel

namespace GramForm

variable {K K' N : ℕ}

/-- **A linear change of the variables** that comes from a change `M` of the momenta. -/
structure Change (E : GramForm L X K) (E' : GramForm L X K') (g : Fin N ↪ Fin K)
    (g' : Fin N ↪ Fin K') (M : Matrix (Fin L ⊕ Fin X) (Fin L ⊕ Fin X) ℝ)
    (Λ : Fin K → Fin K' → ℝ) (e : Fin K → Matrix (Fin X) (Fin X) ℝ) (m : Fin K → ℝ) : Prop where
  last : M.toBlocks₂₁ = 0
  det : |M.toBlocks₁₁.det| = 1
  form : ∀ h, E.B h = Mᵀ * (∑ b, Λ h b • E'.B b) * M + corner L (e h)
  mass : ∀ h, E.m h = ∑ b, Λ h b * E'.m b + m h
  face : ∀ i b, Λ (g i) b = if b = g' i then 1 else 0
  faceE : ∀ i, e (g i) = 0
  faceM : ∀ i, m (g i) = 0

namespace Change

variable {E : GramForm L X K} {E' : GramForm L X K'} {g : Fin N ↪ Fin K} {g' : Fin N ↪ Fin K'}
  {M : Matrix (Fin L ⊕ Fin X) (Fin L ⊕ Fin X) ℝ} {Λ : Fin K → Fin K' → ℝ}
  {e : Fin K → Matrix (Fin X) (Fin X) ℝ} {m : Fin K → ℝ} {d : ℝ}
  {G G' : Matrix (Fin X) (Fin X) ℝ}

theorem Q_eq (C : Change E E' g g' M Λ e m) (y : Fin K → ℝ) :
    E.Q y = Mᵀ * E'.Q (fun a => ∑ b, y b * Λ b a) * M + corner L (∑ b, y b • e b) := by
  have h1 : E'.Q (fun a => ∑ b, y b * Λ b a) = ∑ h, y h • ∑ b, Λ h b • E'.B b := by
    simp only [Q, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  rw [h1, Q, ← corner_sum]
  simp only [C.form, smul_add, Finset.sum_add_distrib, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul]

/-- **`gauss` under a change of the momenta.** The scalar products of the external momenta change
with the matrix `M.toBlocks₂₂`. -/
theorem gauss_eq (C : Change E E' g g' M Λ e m) (hG : M.toBlocks₂₂ * G * M.toBlocks₂₂ᵀ = G')
    (hd : 0 < d) (y : Fin K → ℝ) :
    E.gauss d G y = Real.exp (-∑ b, y b * ((G * e b).trace + m b)) *
      E'.gauss d G' fun a => ∑ b, y b * Λ b a := by
  set y' : Fin K' → ℝ := fun a => ∑ b, y b * Λ b a
  have h0 : M.toBlocks₁₁.det ≠ 0 := fun h => by
    have := C.det
    rw [h, abs_zero] at this
    exact zero_ne_one this
  have h2 : M.toBlocks₁₁.det ^ 2 = 1 := by rw [← sq_abs, C.det, one_pow]
  have hdet : (E.Q y).toBlocks₁₁.det = (E'.Q y').toBlocks₁₁.det := by
    rw [C.Q_eq, toBlocks₁₁_add_corner, toBlocks₁₁_congr C.last, det_mul, det_mul, det_transpose]
    linear_combination (E'.Q y').toBlocks₁₁.det * h2
  rw [gauss, gauss, hdet]
  by_cases h : (E'.Q y').toBlocks₁₁.det = 0
  · rw [h, Real.zero_rpow (by linarith), zero_mul, zero_mul, mul_zero]
  have hm : ∑ h, y h * E.m h = ∑ a, y' a * E'.m a + ∑ b, y b * m b := by
    simp only [C.mass, mul_add, Finset.sum_add_distrib, y', Finset.sum_mul, Finset.mul_sum,
      ← mul_assoc]
    rw [Finset.sum_comm]
  have ht : (G * (M.toBlocks₂₂ᵀ * schurExt (E'.Q y') * M.toBlocks₂₂)).trace =
      (G' * schurExt (E'.Q y')).trace := by
    rw [← hG, ← Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have he : (G * ∑ b, y b • e b).trace = ∑ b, y b * (G * e b).trace := by
    simp only [Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul]
  rw [C.Q_eq, schurExt_add_corner, schurExt_congr C.last h0 h, Matrix.mul_add, trace_add, ht, he,
    hm, mul_left_comm, ← Real.exp_add]
  congr 2
  simp only [mul_add, Finset.sum_add_distrib]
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
    ∑ b, mellinZeroExtend g x b * ((G * e b).trace + m b) = 0 := by
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : b ∈ range g
  · obtain ⟨i, rfl⟩ := hb
    rw [C.faceE, C.faceM, Matrix.mul_zero, trace_zero, add_zero, mul_zero]
  · rw [mellinZeroExtend_off _ _ hb, zero_mul]

open Classical in
/-- **The change of routing**: `n'` is the label of the lines, and each numerator becomes a linear
form with a constant. -/
theorem isVal (C : Change E E' g g' M Λ e m) (hG : M.toBlocks₂₂ * G * M.toBlocks₂₂ᵀ = G')
    (hd : 0 < d) (hl : E'.Lines g')
    (hv : E'.Valued g' d G') {n : Fin K → ℤ} {n' : Fin K' → ℤ} (hf : ∀ i, n' (g' i) = n (g i))
    (h0 : ∀ b ∉ range g', n' b = 0) :
    E.IsVal g d G n (E'.polyVal g' d G' n' (∏ b with b ∉ range g,
      changeForm Λ (fun b => (G * e b).trace + m b) b ^ (-n b).toNat)) := by
  intro k hk
  set w : Fin K → ℝ := fun b => (G * e b).trace + m b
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
  have hsm := E'.smooth_gauss d G'
  -- the density of `E` is a combination of densities of `E'`
  have key : ∀ x ∈ orth (Fin N), ∑ α ∈ q.support, (q.coeff α : ℂ) *
      E'.dens g' d G' (fun b => n' b - α b) (fun b => κ b + α b) x = E.dens g d G n k x := by
    intro x hx
    have hx' := hl.mem_dom (mem_orth.1 hx)
    have h1 : (fun y => (E.gauss d G y : ℂ)) = fun y =>
        (Real.exp (-∑ b, y b * w b) : ℂ) * (E'.gauss d G' fun a => ∑ b, y b * Λ b a : ℝ) := by
      funext y
      rw [C.gauss_eq hG hd, Complex.ofReal_mul]
    have h2 := hsm.insPow_affine Λ w k (y := mellinZeroExtend g x) (by rwa [C.extend])
    rw [C.extend, C.sum_extend, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul] at h2
    have h3 : insPoly (fun y => (E'.gauss d G' y : ℂ)) (mellinZeroExtend g' x)
        (MvPolynomial.monomial κ 1 * q) = ∑ α ∈ q.support, (q.coeff α : ℂ) *
          insPow (fun b => κ b + α b) (fun y => (E'.gauss d G' y : ℂ))
            (mellinZeroExtend g' x) := by
      conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff q]
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [MvPolynomial.monomial_mul_monomial, one_mul, insPoly_monomial]
      rfl
    have h4 : insPow k (fun y => (E.gauss d G y : ℂ)) (mellinZeroExtend g x) =
        insPoly (fun y => (E'.gauss d G' y : ℂ)) (mellinZeroExtend g' x)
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

theorem valued (C : Change E E' g g' M Λ e m) (hG : M.toBlocks₂₂ * G * M.toBlocks₂₂ᵀ = G')
    (hd : 0 < d) (hl : E'.Lines g')
    (hv : E'.Valued g' d G') : E.Valued g d G := fun n _ =>
  ⟨_, C.isVal hG hd hl hv (n' := lab g g' n) (lab_face n) fun _ => lab_off n⟩

open Classical in
/-- **The change of routing for the values.** -/
theorem val_eq (C : Change E E' g g' M Λ e m) (hG : M.toBlocks₂₂ * G * M.toBlocks₂₂ᵀ = G')
    (hd : 0 < d) (hl : E'.Lines g')
    (hv : E'.Valued g' d G') {n : Fin K → ℤ} (hn : Off g n) {n' : Fin K' → ℤ}
    (hf : ∀ i, n' (g' i) = n (g i)) (h0 : ∀ b ∉ range g', n' b = 0) :
    E.val g d G n = E'.polyVal g' d G' n' (∏ b with b ∉ range g,
      changeForm Λ (fun b => (G * e b).trace + m b) b ^ (-n b).toNat) :=
  (C.isVal hG hd hl hv hf h0).val_eq hn

end Change

end GramForm

end QED.DimReg
