/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussChange
public import QED.DimReg.GaussCoord
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Integration by parts for labels with numerators

A `Move E X c e m` is an infinitesimal change `X` of the momenta under which the form of each
variable becomes a combination of the forms of all variables, with the coefficients `c`, of the
square of the external momentum, with the coefficient `e`, and of a constant `m`. This is a linear
identity between the matrices of the variables.

* `Move.gauss_eq`: the identity for the first derivatives of `gauss`;
* `Move.relation`: **integration by parts**, for all labels of a set of lines.
-/

@[expose] public section

open Matrix Set QED.DimReg.F3cJet QED.DimReg.ThreeLoop QED.DimReg.Sector QED.DimReg.DilVal

namespace QED.DimReg

variable {L K N : ℕ}

/-- The Schur complement under a change of the momenta that scales the external momentum. -/
theorem schur_scale {M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ}
    (hM : ∀ j : Fin L, M (Fin.last L) j.castSucc = 0) (hd : (loopBlock M).det ≠ 0)
    {Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ} (hQ : Q.IsSymm) (h : (loopBlock Q).det ≠ 0) :
    schur (Mᵀ * Q * M) = M (Fin.last L) (Fin.last L) ^ 2 * schur Q := by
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
  linear_combination -h3

namespace GaussForm

/-- The form whose variables are the entries of the matrix. -/
def entries (L : ℕ) : GaussForm L ((L + 1) * (L + 1)) where
  B h := single (finProdFinEquiv.symm h).1 (finProdFinEquiv.symm h).2 1
  m _ := 0

theorem entries_Q (P : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) :
    (entries L).Q (fun h => P (finProdFinEquiv.symm h).1 (finProdFinEquiv.symm h).2) = P := by
  rw [Q, ← finProdFinEquiv.sum_comp]
  simp only [entries, Equiv.symm_apply_apply, Fintype.sum_prod_type, smul_single, smul_eq_mul,
    mul_one]
  exact (matrix_eq_sum_single P).symm

/-- **An infinitesimal change `X` of the momenta**, as a linear identity between the forms. -/
structure Move (E : GaussForm L K) (X : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ)
    (c : Fin K → Fin K → ℝ) (e m : Fin K → ℝ) : Prop where
  last : ∀ j : Fin L, X (Fin.last L) j.castSucc = 0
  form : ∀ h, E.B h * X + Xᵀ * E.B h = ∑ b, c h b • E.B b + e h • extSq L
  mass : ∀ h, 0 = ∑ b, c h b * E.m b + m h

variable {E : GaussForm L K} {X : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ} {c : Fin K → Fin K → ℝ}
  {e m : Fin K → ℝ} {g : Fin N ↪ Fin K} {d s : ℝ}

/-- **The identity for the first derivatives** of the integral over the loop momenta. -/
theorem Move.gauss_eq (C : E.Move X c e m) (hE : ∀ h, (E.B h).IsSymm) {y : Fin K → ℝ}
    (hy : y ∈ E.dom) :
    ∑ h, (y h : ℂ) * (∑ b, (c h b : ℂ) * ins b (fun y => (E.gauss d s y : ℂ)) y +
        (s * e h + m h : ℝ) * E.gauss d s y) =
      ((d * ∑ i : Fin L, X i.castSucc i.castSucc +
        2 * X (Fin.last L) (Fin.last L) * (s * schur (E.Q y)) : ℝ) : ℂ) * E.gauss d s y := by
  set f : (Fin K → ℝ) → ℂ := fun y => (E.gauss d s y : ℂ)
  set Q := E.Q y with hQdef
  have hQ : Q.IsSymm := by
    simp only [hQdef, GaussForm.Q, IsSymm, transpose_sum, transpose_smul]
    exact Finset.sum_congr rfl fun h _ => by rw [(hE h).eq]
  have hU : 0 < (loopBlock Q).det := hy
  let z : Fin K → ℝ := fun b => ∑ h, y h * c h b
  let ye : ℝ := ∑ h, y h * e h
  let ym : ℝ := ∑ h, y h * m h
  let R : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ := Q * X + Xᵀ * Q - ye • extSq L
  have hR : ∑ b, z b • E.B b = R := by
    have h1 : ∑ h, y h • (E.B h * X + Xᵀ * E.B h) = Q * X + Xᵀ * Q := by
      simp only [hQdef, GaussForm.Q, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_add_distrib,
        smul_add, Matrix.smul_mul, Matrix.mul_smul]
    have h2 : ∑ h, y h • (E.B h * X + Xᵀ * E.B h) = ∑ b, z b • E.B b + ye • extSq L := by
      simp only [C.form, smul_add, Finset.sum_add_distrib, z, ye, Finset.sum_smul,
        Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
    change _ = Q * X + Xᵀ * Q - ye • extSq L
    rw [← h1, h2, add_sub_cancel_right]
  have hzm : ∑ b, z b * E.m b = -ym := by
    have h1 : ∑ b, z b * E.m b = ∑ h, y h * ∑ b, c h b * E.m b := by
      simp only [z, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [h1, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    linear_combination -(y h) * C.mass h
  -- the function of the entries of the matrix
  let vec (P : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) : Fin ((L + 1) * (L + 1)) → ℝ :=
    fun h => P (finProdFinEquiv.symm h).1 (finProdFinEquiv.symm h).2
  let G : (Fin ((L + 1) * (L + 1)) → ℝ) → ℂ := fun w => ((entries L).gauss d s w : ℂ)
  have hG (P : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) :
      G (vec P) = (((loopBlock P).det ^ (-d / 2) * Real.exp (-(s * schur P)) : ℝ) : ℂ) := by
    simp only [G, gauss, vec, entries_Q]
    simp [entries]
  have hvQ : vec Q ∈ (entries L).dom := by
    change 0 < (loopBlock ((entries L).Q (vec Q))).det
    rw [entries_Q]
    exact hU
  have hGd := ((entries L).smooth_gauss d s).differentiableAt hvQ
  -- two curves with the same direction
  have hcurve (P : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) :
      HasDerivAt (fun t : ℝ => G (vec (Q + t • R + t ^ 2 • P))) (fderiv ℝ G (vec Q) (vec R)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => vec (Q + t • R + t ^ 2 • P)) (vec R) 0 := by
      refine hasDerivAt_pi.2 fun h => ?_
      simp only [vec, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have h2 := (((hasDerivAt_id' (0 : ℝ)).mul_const
        (R (finProdFinEquiv.symm h).1 (finProdFinEquiv.symm h).2)).const_add
          (Q (finProdFinEquiv.symm h).1 (finProdFinEquiv.symm h).2)).add
        ((hasDerivAt_pow 2 (0 : ℝ)).mul_const
          (P (finProdFinEquiv.symm h).1 (finProdFinEquiv.symm h).2))
      exact (h2.congr_of_eventuallyEq (.of_forall fun t => rfl)).congr_deriv (by simp)
    have h3 : vec (Q + (0 : ℝ) • R + (0 : ℝ) ^ 2 • P) = vec Q := by simp
    have h4 : HasFDerivAt G (fderiv ℝ G (vec Q)) (vec (Q + (0 : ℝ) • R + (0 : ℝ) ^ 2 • P)) := by
      rw [h3]; exact hGd.hasFDerivAt
    exact h4.comp_hasDerivAt 0 h1
  -- the first curve: the variables move in the direction `z`
  have hf : fderiv ℝ f y z = ((ym : ℝ) : ℂ) * f y +
      Real.exp (-∑ h, y h * E.m h) * fderiv ℝ G (vec Q) (vec R) := by
    have h1 : HasDerivAt (fun t : ℝ => y + t • z) z 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const z).const_add y
    have h2 : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • z) := by
      rw [zero_smul, add_zero]
      exact ((E.smooth_gauss d s).differentiableAt hy).hasFDerivAt
    have h3 := h2.comp_hasDerivAt 0 h1
    have h4 (t : ℝ) : f (y + t • z) = Real.exp (-∑ h, y h * E.m h + t * ym) *
        G (vec (Q + t • R + t ^ 2 • 0)) := by
      have h5 : E.Q (y + t • z) = Q + t • R := by
        rw [← hR]
        simp only [hQdef, GaussForm.Q, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
          Finset.sum_add_distrib, mul_smul, Finset.smul_sum]
      have h6 : ∑ h, (y + t • z) h * E.m h = ∑ h, y h * E.m h - t * ym := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
          mul_assoc, ← Finset.mul_sum, hzm]
        ring
      rw [smul_zero, add_zero, hG, ← Complex.ofReal_mul]
      simp only [f, gauss, h5, h6]
      congr 1
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    have h7 : HasDerivAt (fun t : ℝ => (Real.exp (-∑ h, y h * E.m h + t * ym) : ℂ))
        ((Real.exp (-∑ h, y h * E.m h) * ym : ℝ) : ℂ) 0 := by
      have := (((hasDerivAt_id' (0 : ℝ)).mul_const ym).const_add (-∑ h, y h * E.m h)).exp
      simpa using this.ofReal_comp
    have h8 := h7.mul (hcurve 0)
    have h9 := h3.unique (h8.congr_of_eventuallyEq (.of_forall fun t => h4 t))
    rw [h9]
    have h10 := h4 0
    simp only [zero_smul, add_zero, zero_mul] at h10 ⊢
    rw [h10]
    push_cast
    ring
  -- the second curve: the momenta change
  have hG' : fderiv ℝ G (vec Q) (vec R) = ((-(d * ∑ i : Fin L, X i.castSucc i.castSucc) -
      s * (2 * X (Fin.last L) (Fin.last L) * schur Q - ye) : ℝ) : ℂ) * G (vec Q) := by
    let M (t : ℝ) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ := 1 + t • X
    have hM (t : ℝ) (j : Fin L) : M t (Fin.last L) j.castSucc = 0 := by
      simp [M, C.last, (Fin.castSucc_lt_last j).ne']
    have hMl (t : ℝ) : loopBlock (M t) = 1 + t • loopBlock X := by
      refine Matrix.ext fun i j => ?_
      simp [M, loopBlock, one_apply]
    have hcong (t : ℝ) : Q + t • R + t ^ 2 • (Xᵀ * Q * X) =
        (M t)ᵀ * Q * M t + (-(t * ye)) • extSq L := by
      simp only [M, R, transpose_add, transpose_one, transpose_smul, Matrix.add_mul,
        Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
        smul_add, smul_sub, smul_smul, neg_smul, pow_two]
      abel
    let δ : ℝ → ℝ := fun t => (loopBlock (M t)).det
    have hδ : HasDerivAt δ (∑ i : Fin L, X i.castSucc i.castSucc) 0 := by
      obtain ⟨p, hp⟩ : ∃ p : Polynomial ℝ, ∀ t, δ t =
          1 + trace (loopBlock X) * t + p.eval t * t ^ 2 :=
        ⟨_, fun t => by simp only [δ, hMl]; exact det_one_add_smul t (loopBlock X)⟩
      have h1 := (((hasDerivAt_id' (0 : ℝ)).const_mul (trace (loopBlock X))).const_add 1).add
        ((p.hasDerivAt 0).mul (hasDerivAt_pow 2 (0 : ℝ)))
      refine (h1.congr_of_eventuallyEq (.of_forall fun t => hp t)).congr_deriv ?_
      simp [trace, loopBlock]
    have hδ0 : δ 0 = 1 := by simp [δ, hMl]
    have h1 : ∀ᶠ t in nhds (0 : ℝ), δ t ≠ 0 :=
      hδ.continuousAt.eventually_ne (by rw [hδ0]; exact one_ne_zero)
    let ψ : ℝ → ℝ := fun t => (δ t ^ 2 * (loopBlock Q).det) ^ (-d / 2) *
      Real.exp (-(s * ((1 + t * X (Fin.last L) (Fin.last L)) ^ 2 * schur Q - t * ye)))
    have h2 : (fun t : ℝ => G (vec (Q + t • R + t ^ 2 • (Xᵀ * Q * X)))) =ᶠ[nhds 0]
        fun t => (ψ t : ℂ) := by
      filter_upwards [h1] with t ht
      rw [hG, hcong, loopBlock_add_ext, schur_add_ext, schur_scale (hM t) ht hQ hU.ne',
        loopBlock_congr (hM t), det_mul, det_mul, det_transpose]
      have h3 : M t (Fin.last L) (Fin.last L) = 1 + t * X (Fin.last L) (Fin.last L) := by
        simp [M]
      rw [h3]
      simp only [ψ, δ]
      congr 3
      ring
    have h3 : HasDerivAt ψ ((-(d * ∑ i : Fin L, X i.castSucc i.castSucc) -
        s * (2 * X (Fin.last L) (Fin.last L) * schur Q - ye)) * ψ 0) 0 := by
      have a1 := ((hδ.pow 2).mul_const (loopBlock Q).det).rpow_const (p := -d / 2)
        (.inl (by simp [hδ0, hU.ne']))
      have a2 := (((((((hasDerivAt_id' (0 : ℝ)).mul_const
        (X (Fin.last L) (Fin.last L))).const_add 1).pow 2).mul_const (schur Q)).sub
          ((hasDerivAt_id' (0 : ℝ)).mul_const ye)).const_mul s).neg.exp
      refine (a1.mul a2).congr_deriv ?_
      simp only [ψ, hδ0, Pi.pow_apply, Pi.sub_apply, Pi.neg_apply, one_pow, one_mul, zero_mul,
        add_zero, sub_zero, Real.rpow_sub_one hU.ne']
      field_simp
      ring
    have h4 := ((hcurve _).congr_of_eventuallyEq h2.symm).unique h3.ofReal_comp
    have h5 : (ψ 0 : ℂ) = G (vec Q) := by
      rw [hG]
      simp [ψ, hδ0]
    rw [h4, ← h5, Complex.ofReal_mul]
  have hfG : f y = Real.exp (-∑ h, y h * E.m h) * G (vec Q) := by
    rw [hG, ← Complex.ofReal_mul]
    simp only [f, gauss, ← hQdef]
    congr 1
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  -- the derivatives in the variables
  have hins : ∑ h, (y h : ℂ) * ∑ b, (c h b : ℂ) * ins b f y = -fderiv ℝ f y z := by
    have h1 : z = ∑ b, z b • Pi.single b (1 : ℝ) := by
      funext b
      simp [Finset.sum_apply, Pi.single_apply]
    have h2 (b : Fin K) : ins b f y = -fderiv ℝ f y (Pi.single b 1) :=
      (E.smooth_gauss d s).ins_eq b hy
    rw [h1, map_sum, ← Finset.sum_neg_distrib]
    simp only [map_smul, h2, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [z, Finset.sum_smul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Complex.real_smul]
    push_cast
    ring
  have hlin : ∑ h, (y h : ℂ) * ((s * e h + m h : ℝ) * f y) = ((s * ye + ym : ℝ) : ℂ) * f y := by
    simp only [ye, ym, Finset.mul_sum, ← Finset.sum_add_distrib]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun h _ => by ring
  simp only [mul_add, Finset.sum_add_distrib] at hins hlin ⊢
  refine (congrArg₂ (· + ·) hins hlin).trans ?_
  rw [hf, hG', mul_left_comm, ← hfG]
  change _ = _ * f y
  push_cast
  ring

/-! ### The relation for the values -/

/-- The iterated derivatives of a finite sum. -/
theorem insPow_sum {ι : Type*} (T : Finset ι) {Ω : Set (Fin K → ℝ)} (hΩ : IsOpen Ω)
    {F : ι → (Fin K → ℝ) → ℂ} (hF : ∀ i, Smooth Ω (F i)) (k : Fin K → ℕ) :
    EqOn (insPow k fun y => ∑ i ∈ T, F i y) (fun y => ∑ i ∈ T, insPow k (F i) y) Ω := by
  have h := insPow_induction (ι := Option ι) (p := fun _ G => (∀ i, Smooth Ω (G (some i))) ∧
    EqOn (G none) (fun y => ∑ i ∈ T, G (some i) y) Ω)
    (fun _ b G ⟨h1, h2⟩ => ⟨fun i => (h1 i).ins b, fun y hy => ?_⟩)
    (f := fun o => o.elim (fun y => ∑ i ∈ T, F i y) F) ⟨hF, fun _ _ => rfl⟩ k
  · exact h.2
  · have h3 : Smooth Ω fun y => ∑ i ∈ T, G (some i) y :=
      ⟨hΩ, ContDiffOn.sum fun i _ => (h1 i).contDiffOn⟩
    change ins b (G none) y = ∑ i ∈ T, ins b (G (some i)) y
    rw [Smooth.ins_congr hΩ h2 b hy, h3.ins_eq b hy]
    simp only [(h1 _).ins_eq b hy]
    rw [fderiv_fun_sum fun i _ => (h1 i).differentiableAt hy]
    simp

/-- The iterated derivatives of a constant multiple. -/
theorem insPow_const_mul (r : ℂ) (f : (Fin K → ℝ) → ℂ) (k : Fin K → ℕ) :
    insPow k (fun y => r * f y) = fun y => r * insPow k f y := by
  refine insPow_induction (ι := Bool) (p := fun _ F => F true = fun y => r * F false y)
    (fun _ i F hF => ?_) (f := fun b => bif b then fun y => r * f y else f) rfl k
  funext y
  simp only [hF, F3cJet.ins, deriv_const_mul_field]
  ring

/-- The combination of values as a linear functional. -/
theorem polyVal_eq (n : Fin K → ℤ) (q : MvPolynomial (Fin K) ℝ) : E.polyVal g d s n q =
    (MvPolynomial.basisMonomials (Fin K) ℝ).constr ℝ (fun α => E.val g d s fun b => n b - α b)
      q := by
  have h1 (α : Fin K →₀ ℕ) (r : ℝ) : (MvPolynomial.basisMonomials (Fin K) ℝ).constr ℝ
      (fun α => E.val g d s fun b => n b - α b) (MvPolynomial.monomial α r) =
        (r : ℂ) * E.val g d s fun b => n b - α b := by
    have h := (MvPolynomial.basisMonomials (Fin K) ℝ).constr_basis ℝ
      (fun α => E.val g d s fun b => n b - α b) α
    rw [MvPolynomial.coe_basisMonomials] at h
    rw [show (MvPolynomial.monomial α r : MvPolynomial (Fin K) ℝ) =
      r • MvPolynomial.monomial α 1 by simp [MvPolynomial.smul_monomial], map_smul,
      Complex.real_smul]
    exact congrArg ((r : ℂ) * ·) h
  conv_rhs => rw [← MvPolynomial.support_sum_monomial_coeff q]
  rw [map_sum, polyVal]
  exact Finset.sum_congr rfl fun α _ => (h1 α _).symm

/-- A linear form with a constant lowers one power, or none. -/
theorem polyVal_linear (n : Fin K → ℤ) (a : Fin K → ℝ) (r : ℝ) :
    E.polyVal g d s n (∑ b, MvPolynomial.C (a b) * MvPolynomial.X b + MvPolynomial.C r) =
      ∑ b, (a b : ℂ) * E.val g d s (n - Pi.single b 1) + r * E.val g d s n := by
  classical
  have h1 (α : Fin K →₀ ℕ) (r : ℝ) : E.polyVal g d s n (MvPolynomial.monomial α r) =
      (r : ℂ) * E.val g d s fun b => n b - α b := by
    by_cases hr : r = 0
    · simp [hr, polyVal]
    · rw [polyVal, MvPolynomial.support_monomial, ite_eq_right hr, Finset.sum_singleton,
        MvPolynomial.coeff_monomial, ite_eq_left rfl]
  have h2 (b : Fin K) : MvPolynomial.C (a b) * MvPolynomial.X b =
      (MvPolynomial.monomial (Finsupp.single b 1) (a b) : MvPolynomial (Fin K) ℝ) := by
    rw [MvPolynomial.C_mul_X_eq_monomial]
  have h3 : (MvPolynomial.C r : MvPolynomial (Fin K) ℝ) = MvPolynomial.monomial 0 r := rfl
  rw [polyVal_eq, map_add, map_sum]
  simp only [← polyVal_eq, h2, h3, h1]
  congr 1
  · refine Finset.sum_congr rfl fun b _ => ?_
    congr 2
    funext h
    by_cases hb : h = b
    · subst hb; simp
    · simp [hb]
  · simp

/-- The right side of the relation of a move, at the label `n`. -/
noncomputable def moveSum (E : GaussForm L K) (g : Fin N ↪ Fin K) (d s : ℝ)
    (c : Fin K → Fin K → ℝ) (e m : Fin K → ℝ) (n : Fin K → ℤ) : ℂ :=
  ∑ h, (n h : ℂ) * (∑ b, (c h b : ℂ) * E.val g d s (n + Pi.single h 1 - Pi.single b 1) +
    (s * e h + m h : ℝ) * E.val g d s (n + Pi.single h 1))

/-- The value of the density with the left side of the identity of a move. -/
theorem Move.hasVal_sum (hl : E.Lines g s) (hv : E.Valued g d s) {n : Fin K → ℤ} (hn : Off g n)
    {k : Fin K → ℕ} (hk : Lift g n k) : HasVal (densOf g n k fun y =>
      ∑ h, (y h : ℂ) * (∑ b, (c h b : ℂ) * ins b (fun y => (E.gauss d s y : ℂ)) y +
        (s * e h + m h : ℝ) * E.gauss d s y)) (E.moveSum g d s c e m n) := by
  have hsm := E.smooth_gauss d s
  let q (h : Fin K) : MvPolynomial (Fin K) ℝ :=
    ∑ b, MvPolynomial.C (c h b) * MvPolynomial.X b + MvPolynomial.C (s * e h + m h)
  have hq (h : Fin K) {y : Fin K → ℝ} (hy : y ∈ E.dom) :
      insPoly (fun y => (E.gauss d s y : ℂ)) y (q h) =
        ∑ b, (c h b : ℂ) * ins b (fun y => (E.gauss d s y : ℂ)) y +
          (s * e h + m h : ℝ) * E.gauss d s y := by
    simp only [q]
    rw [map_add, map_sum, show (MvPolynomial.C (s * e h + m h) : MvPolynomial (Fin K) ℝ) =
      MvPolynomial.monomial 0 (s * e h + m h) from rfl]
    simp only [MvPolynomial.C_mul_X_eq_monomial, insPoly_monomial]
    congr 1
    · refine Finset.sum_congr rfl fun b _ => ?_
      have h1 := hsm.ins_insPow 0 b hy
      rw [insPow_zero, zero_add] at h1
      rw [h1]
      congr 2
      funext a
      simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
    · congr 1
      exact congrFun (insPow_zero _) y
  have h1 := HasVal.finset_sum Finset.univ fun h _ =>
    hasVal_coord hl hv hn hk h (q h)
  have h2 : ∑ h, (n h : ℂ) * E.polyVal g d s (n + Pi.single h 1) (q h) =
      E.moveSum g d s c e m n := by
    simp only [q, polyVal_linear, moveSum]
  rw [h2] at h1
  refine h1.congr fun x hx => ?_
  have hx' := hl.mem_dom (mem_orth.1 hx)
  simp only [densOf, ← Finset.mul_sum]
  congr 1
  refine (insPow_sum Finset.univ hsm.isOpen (fun h => (hsm.insPoly (q h)).mul_coord h) k
    hx').symm.trans (insPow_congr hsm.isOpen (fun y hy => ?_) k hx')
  exact Finset.sum_congr rfl fun h _ => by rw [hq h hy]

/-- **Integration by parts**, for all labels of the lines `g`, with numerators. -/
theorem Move.relation (C : E.Move X c e m) (hX : X (Fin.last L) (Fin.last L) = 0)
    (hl : E.Lines g s) (hv : E.Valued g d s) {n : Fin K → ℤ} (hn : Off g n) :
    ((d * ∑ i : Fin L, X i.castSucc i.castSucc : ℝ) : ℂ) * E.val g d s n =
      E.moveSum g d s c e m n := by
  obtain ⟨k, hk⟩ := exists_lift hn
  have hsm := E.smooth_gauss d s
  have h1 := ((hv.isVal hn) k hk).const_mul ((d * ∑ i : Fin L, X i.castSucc i.castSucc : ℝ) : ℂ)
  refine h1.unique ((Move.hasVal_sum hl hv hn hk).congr fun x hx => ?_)
  have hx' := hl.mem_dom (mem_orth.1 hx)
  rw [dens_eq, densOf, densOf, mul_left_comm]
  congr 1
  rw [insPow_congr hsm.isOpen (fun y hy => C.gauss_eq hl.symm hy) k hx']
  simp only [hX, mul_zero, zero_mul, add_zero]
  exact congrFun (insPow_const_mul _ _ k) _

end GaussForm

end QED.DimReg
