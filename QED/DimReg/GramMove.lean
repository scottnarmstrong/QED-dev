/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GramChange
public import QED.DimReg.GramCoord
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Integration by parts with several external momenta

A `Move E Y c e m` is an infinitesimal change `Y` of the momenta under which the form of each
variable becomes a combination of the forms of all variables, with the coefficients `c`, of a form
`e` in the external momenta alone, and of a constant `m`. This is a linear identity between the
matrices of the variables. The external momenta may change by combinations of the external momenta.

* `Move.gauss_eq`: the identity for the first derivatives of `gauss`;
* `Move.relation`: **integration by parts**, for all labels of a set of lines, if the external
  momenta do not change.
-/

@[expose] public section

open Matrix Set QED.DimReg.F3cJet QED.DimReg.ThreeLoop QED.DimReg.Sector QED.DimReg.DilVal
open QED.DimReg.GaussForm (Off Lift exists_lift densOf insPow_congr insPow_sum insPow_const_mul)

namespace QED.DimReg.GramForm

variable {L X K N : ℕ}

/-- The pairs of indices of the matrix. -/
abbrev Pairs (L X : ℕ) : Type := (Fin L ⊕ Fin X) × (Fin L ⊕ Fin X)

/-- The entries of a matrix as a list. -/
noncomputable def entriesOf (P : Matrix (Fin L ⊕ Fin X) (Fin L ⊕ Fin X) ℝ) :
    Fin (Fintype.card (Pairs L X)) → ℝ :=
  fun h => P ((Fintype.equivFin (Pairs L X)).symm h).1 ((Fintype.equivFin (Pairs L X)).symm h).2

/-- The form whose variables are the entries of the matrix. -/
noncomputable def entries (L X : ℕ) : GramForm L X (Fintype.card (Pairs L X)) where
  B h := single ((Fintype.equivFin (Pairs L X)).symm h).1
    ((Fintype.equivFin (Pairs L X)).symm h).2 1
  m _ := 0

theorem entries_Q (P : Matrix (Fin L ⊕ Fin X) (Fin L ⊕ Fin X) ℝ) :
    (entries L X).Q (entriesOf P) = P := by
  rw [Q, ← (Fintype.equivFin (Pairs L X)).sum_comp]
  simp only [entries, entriesOf, Equiv.symm_apply_apply, smul_single, smul_eq_mul, mul_one]
  rw [Fintype.sum_prod_type]
  exact (matrix_eq_sum_single P).symm

/-- **An infinitesimal change `Y` of the momenta**, as a linear identity between the forms. -/
structure Move (E : GramForm L X K) (Y : Matrix (Fin L ⊕ Fin X) (Fin L ⊕ Fin X) ℝ)
    (c : Fin K → Fin K → ℝ) (e : Fin K → Matrix (Fin X) (Fin X) ℝ) (m : Fin K → ℝ) : Prop where
  last : Y.toBlocks₂₁ = 0
  form : ∀ h, E.B h * Y + Yᵀ * E.B h = ∑ b, c h b • E.B b + corner L (e h)
  mass : ∀ h, 0 = ∑ b, c h b * E.m b + m h

variable {E : GramForm L X K} {Y : Matrix (Fin L ⊕ Fin X) (Fin L ⊕ Fin X) ℝ}
  {c : Fin K → Fin K → ℝ} {e : Fin K → Matrix (Fin X) (Fin X) ℝ} {m : Fin K → ℝ}
  {g : Fin N ↪ Fin K} {d : ℝ} {G : Matrix (Fin X) (Fin X) ℝ}

/-- **The identity for the first derivatives** of the integral over the loop momenta. -/
theorem Move.gauss_eq (C : E.Move Y c e m) {y : Fin K → ℝ} (hy : y ∈ E.dom) :
    ∑ h, (y h : ℂ) * (∑ b, (c h b : ℂ) * ins b (fun y => (E.gauss d G y : ℂ)) y +
        ((G * e h).trace + m h : ℝ) * E.gauss d G y) =
      ((d * Y.toBlocks₁₁.trace + (G * (schurExt (E.Q y) * Y.toBlocks₂₂ +
        Y.toBlocks₂₂ᵀ * schurExt (E.Q y))).trace : ℝ) : ℂ) * E.gauss d G y := by
  set f : (Fin K → ℝ) → ℂ := fun y => (E.gauss d G y : ℂ)
  set Q := E.Q y with hQdef
  have hU : 0 < Q.toBlocks₁₁.det := hy
  let z : Fin K → ℝ := fun b => ∑ h, y h * c h b
  let ye : Matrix (Fin X) (Fin X) ℝ := ∑ h, y h • e h
  let ym : ℝ := ∑ h, y h * m h
  let R : Matrix (Fin L ⊕ Fin X) (Fin L ⊕ Fin X) ℝ := Q * Y + Yᵀ * Q - corner L ye
  have hR : ∑ b, z b • E.B b = R := by
    have h1 : ∑ h, y h • (E.B h * Y + Yᵀ * E.B h) = Q * Y + Yᵀ * Q := by
      simp only [hQdef, GramForm.Q, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_add_distrib,
        smul_add, Matrix.smul_mul, Matrix.mul_smul]
    have h2 : ∑ h, y h • (E.B h * Y + Yᵀ * E.B h) = ∑ b, z b • E.B b + corner L ye := by
      simp only [C.form, smul_add, Finset.sum_add_distrib, z, ye, ← corner_sum, Finset.sum_smul,
        Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
    change _ = Q * Y + Yᵀ * Q - corner L ye
    rw [← h1, h2, add_sub_cancel_right]
  have hzm : ∑ b, z b * E.m b = -ym := by
    have h1 : ∑ b, z b * E.m b = ∑ h, y h * ∑ b, c h b * E.m b := by
      simp only [z, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [h1, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    linear_combination -(y h) * C.mass h
  -- the function of the entries of the matrix
  let H : (Fin (Fintype.card (Pairs L X)) → ℝ) → ℂ :=
    fun w => ((entries L X).gauss d G w : ℂ)
  have hH (P : Matrix (Fin L ⊕ Fin X) (Fin L ⊕ Fin X) ℝ) :
      H (entriesOf P) =
        ((P.toBlocks₁₁.det ^ (-d / 2) * Real.exp (-(G * schurExt P).trace) : ℝ) : ℂ) := by
    simp only [H, gauss, entries_Q]
    simp [entries]
  have hvQ : entriesOf Q ∈ (entries L X).dom := by
    change 0 < ((entries L X).Q (entriesOf Q)).toBlocks₁₁.det
    rw [entries_Q]
    exact hU
  have hHd := ((entries L X).smooth_gauss d G).differentiableAt hvQ
  -- two curves with the same direction
  have hcurve (P : Matrix (Fin L ⊕ Fin X) (Fin L ⊕ Fin X) ℝ) :
      HasDerivAt (fun t : ℝ => H (entriesOf (Q + t • R + t ^ 2 • P)))
        (fderiv ℝ H (entriesOf Q) (entriesOf R)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => entriesOf (Q + t • R + t ^ 2 • P)) (entriesOf R) 0 := by
      refine hasDerivAt_pi.2 fun h => ?_
      simp only [entriesOf, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have h2 := (((hasDerivAt_id' (0 : ℝ)).mul_const
        (entriesOf R h)).const_add
          (entriesOf Q h)).add
        ((hasDerivAt_pow 2 (0 : ℝ)).mul_const
          (entriesOf P h))
      exact (h2.congr_of_eventuallyEq (.of_forall fun t => rfl)).congr_deriv (by simp [entriesOf])
    have h3 : entriesOf (Q + (0 : ℝ) • R + (0 : ℝ) ^ 2 • P) = entriesOf Q := by simp
    have h4 : HasFDerivAt H (fderiv ℝ H (entriesOf Q))
        (entriesOf (Q + (0 : ℝ) • R + (0 : ℝ) ^ 2 • P)) := by
      rw [h3]; exact hHd.hasFDerivAt
    exact h4.comp_hasDerivAt 0 h1
  -- the first curve: the variables move in the direction `z`
  have hf : fderiv ℝ f y z = ((ym : ℝ) : ℂ) * f y +
      Real.exp (-∑ h, y h * E.m h) * fderiv ℝ H (entriesOf Q) (entriesOf R) := by
    have h1 : HasDerivAt (fun t : ℝ => y + t • z) z 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const z).const_add y
    have h2 : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • z) := by
      rw [zero_smul, add_zero]
      exact ((E.smooth_gauss d G).differentiableAt hy).hasFDerivAt
    have h3 := h2.comp_hasDerivAt 0 h1
    have h4 (t : ℝ) : f (y + t • z) = Real.exp (-∑ h, y h * E.m h + t * ym) *
        H (entriesOf (Q + t • R + t ^ 2 • 0)) := by
      have h5 : E.Q (y + t • z) = Q + t • R := by
        rw [← hR]
        simp only [hQdef, GramForm.Q, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
          Finset.sum_add_distrib, mul_smul, Finset.smul_sum]
      have h6 : ∑ h, (y + t • z) h * E.m h = ∑ h, y h * E.m h - t * ym := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
          mul_assoc, ← Finset.mul_sum, hzm]
        ring
      rw [smul_zero, add_zero, hH, ← Complex.ofReal_mul]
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
  have hH' : fderiv ℝ H (entriesOf Q) (entriesOf R) = ((-(d * Y.toBlocks₁₁.trace) -
      ((G * (schurExt Q * Y.toBlocks₂₂ + Y.toBlocks₂₂ᵀ * schurExt Q)).trace -
        (G * ye).trace) : ℝ) : ℂ) * H (entriesOf Q) := by
    let M (t : ℝ) : Matrix (Fin L ⊕ Fin X) (Fin L ⊕ Fin X) ℝ := 1 + t • Y
    have hM (t : ℝ) : (M t).toBlocks₂₁ = 0 := by
      have h0 (i j) : Y (.inr i) (.inl j) = 0 := congrFun (congrFun C.last i) j
      ext i j
      simp [M, toBlocks₂₁, h0]
    have hMl (t : ℝ) : (M t).toBlocks₁₁ = 1 + t • Y.toBlocks₁₁ := by
      ext i j
      simp [M, toBlocks₁₁, one_apply]
    have hMr (t : ℝ) : (M t).toBlocks₂₂ = 1 + t • Y.toBlocks₂₂ := by
      ext i j
      simp [M, toBlocks₂₂, one_apply]
    have hcong (t : ℝ) : Q + t • R + t ^ 2 • (Yᵀ * Q * Y) =
        (M t)ᵀ * Q * M t + corner L (-(t • ye)) := by
      simp only [M, R, transpose_add, transpose_one, transpose_smul, Matrix.add_mul,
        Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
        smul_add, smul_sub, smul_smul, pow_two]
      rw [show corner L (-(t • ye)) = -(t • corner L ye) by
        ext (i | i) (j | j) <;> simp [corner]]
      abel
    let δ : ℝ → ℝ := fun t => (M t).toBlocks₁₁.det
    have hδ : HasDerivAt δ Y.toBlocks₁₁.trace 0 := by
      obtain ⟨p, hp⟩ : ∃ p : Polynomial ℝ, ∀ t, δ t =
          1 + Y.toBlocks₁₁.trace * t + p.eval t * t ^ 2 :=
        ⟨_, fun t => by simp only [δ, hMl]; exact det_one_add_smul t Y.toBlocks₁₁⟩
      have h1 := (((hasDerivAt_id' (0 : ℝ)).const_mul (Y.toBlocks₁₁.trace)).const_add 1).add
        ((p.hasDerivAt 0).mul (hasDerivAt_pow 2 (0 : ℝ)))
      refine (h1.congr_of_eventuallyEq (.of_forall fun t => hp t)).congr_deriv ?_
      simp
    have hδ0 : δ 0 = 1 := by simp [δ, hMl]
    have h1 : ∀ᶠ t in nhds (0 : ℝ), δ t ≠ 0 :=
      hδ.continuousAt.eventually_ne (by rw [hδ0]; exact one_ne_zero)
    set S := schurExt Q
    set R₂ := Y.toBlocks₂₂
    let τ : ℝ := (G * (S * R₂ + R₂ᵀ * S)).trace
    let ω : ℝ := (G * (R₂ᵀ * S * R₂)).trace
    have hτ (t : ℝ) : (G * ((1 + t • R₂)ᵀ * S * (1 + t • R₂) + -(t • ye))).trace =
        (G * S).trace + t * (τ - (G * ye).trace) + t ^ 2 * ω := by
      simp only [τ, ω, transpose_add, transpose_one, transpose_smul, Matrix.add_mul,
        Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_neg, trace_add, trace_smul, trace_neg, smul_eq_mul]
      ring
    let ψ : ℝ → ℝ := fun t => (δ t ^ 2 * Q.toBlocks₁₁.det) ^ (-d / 2) *
      Real.exp (-((G * S).trace + t * (τ - (G * ye).trace) + t ^ 2 * ω))
    have h2 : (fun t : ℝ => H (entriesOf (Q + t • R + t ^ 2 • (Yᵀ * Q * Y)))) =ᶠ[nhds 0]
        fun t => (ψ t : ℂ) := by
      filter_upwards [h1] with t ht
      rw [hH, hcong, toBlocks₁₁_add_corner, schurExt_add_corner, schurExt_congr (hM t) ht hU.ne',
        toBlocks₁₁_congr (hM t), det_mul, det_mul, det_transpose, hMr, hτ]
      simp only [ψ, δ]
      congr 3
      ring
    have h3 : HasDerivAt ψ ((-(d * Y.toBlocks₁₁.trace) - (τ - (G * ye).trace)) * ψ 0) 0 := by
      have a1 := ((hδ.pow 2).mul_const Q.toBlocks₁₁.det).rpow_const (p := -d / 2)
        (.inl (by simp [hδ0, hU.ne']))
      have a2 := ((((hasDerivAt_id' (0 : ℝ)).mul_const (τ - (G * ye).trace)).const_add
        (G * S).trace).add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const ω)).neg.exp
      refine (a1.mul a2).congr_deriv ?_
      simp only [ψ, hδ0, Pi.pow_apply, Pi.add_apply, Pi.neg_apply, one_pow, one_mul, zero_mul,
        add_zero, Real.rpow_sub_one hU.ne']
      field_simp
      ring
    have h4 := ((hcurve _).congr_of_eventuallyEq h2.symm).unique h3.ofReal_comp
    have h5 : (ψ 0 : ℂ) = H (entriesOf Q) := by
      rw [hH]
      simp [ψ, hδ0, S]
    rw [h4, ← h5, Complex.ofReal_mul]
  have hfH : f y = Real.exp (-∑ h, y h * E.m h) * H (entriesOf Q) := by
    rw [hH, ← Complex.ofReal_mul]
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
      (E.smooth_gauss d G).ins_eq b hy
    rw [h1, map_sum, ← Finset.sum_neg_distrib]
    simp only [map_smul, h2, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [z, Finset.sum_smul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Complex.real_smul]
    push_cast
    ring
  have hlin : ∑ h, (y h : ℂ) * (((G * e h).trace + m h : ℝ) * f y) =
      (((G * ye).trace + ym : ℝ) : ℂ) * f y := by
    simp only [ye, ym, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul,
      ← Finset.sum_add_distrib]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun h _ => by ring
  set σ : ℝ := (G * (schurExt Q * Y.toBlocks₂₂ + Y.toBlocks₂₂ᵀ * schurExt Q)).trace
  clear_value σ
  simp only [mul_add, Finset.sum_add_distrib] at hins hlin ⊢
  refine (congrArg₂ (· + ·) hins hlin).trans ?_
  rw [hf, hH', mul_left_comm, ← hfH]
  change _ = _ * f y
  push_cast
  ring

/-! ### The relation for the values -/

/-- The right side of the relation of a move, at the label `n`. -/
noncomputable def moveSum (E : GramForm L X K) (g : Fin N ↪ Fin K) (d : ℝ)
    (G : Matrix (Fin X) (Fin X) ℝ)
    (c : Fin K → Fin K → ℝ) (e : Fin K → Matrix (Fin X) (Fin X) ℝ)
    (m : Fin K → ℝ) (n : Fin K → ℤ) : ℂ :=
  ∑ h, (n h : ℂ) * (∑ b, (c h b : ℂ) * E.val g d G (n + Pi.single h 1 - Pi.single b 1) +
    ((G * e h).trace + m h : ℝ) * E.val g d G (n + Pi.single h 1))

/-- The value of the density with the left side of the identity of a move. -/
theorem Move.hasVal_sum (hl : E.Lines g) (hv : E.Valued g d G) {n : Fin K → ℤ} (hn : Off g n)
    {k : Fin K → ℕ} (hk : Lift g n k) : HasVal (densOf g n k fun y =>
      ∑ h, (y h : ℂ) * (∑ b, (c h b : ℂ) * ins b (fun y => (E.gauss d G y : ℂ)) y +
        ((G * e h).trace + m h : ℝ) * E.gauss d G y)) (E.moveSum g d G c e m n) := by
  have hsm := E.smooth_gauss d G
  let q (h : Fin K) : MvPolynomial (Fin K) ℝ :=
    ∑ b, MvPolynomial.C (c h b) * MvPolynomial.X b + MvPolynomial.C ((G * e h).trace + m h)
  have hq (h : Fin K) {y : Fin K → ℝ} (hy : y ∈ E.dom) :
      insPoly (fun y => (E.gauss d G y : ℂ)) y (q h) =
        ∑ b, (c h b : ℂ) * ins b (fun y => (E.gauss d G y : ℂ)) y +
          ((G * e h).trace + m h : ℝ) * E.gauss d G y := by
    simp only [q]
    rw [map_add, map_sum, show (MvPolynomial.C ((G * e h).trace + m h) : MvPolynomial (Fin K) ℝ) =
      MvPolynomial.monomial 0 ((G * e h).trace + m h) from rfl]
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
  have h2 : ∑ h, (n h : ℂ) * E.polyVal g d G (n + Pi.single h 1) (q h) =
      E.moveSum g d G c e m n := by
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
theorem Move.relation (C : E.Move Y c e m) (hY : Y.toBlocks₂₂ = 0)
    (hl : E.Lines g) (hv : E.Valued g d G) {n : Fin K → ℤ} (hn : Off g n) :
    ((d * Y.toBlocks₁₁.trace : ℝ) : ℂ) * E.val g d G n =
      E.moveSum g d G c e m n := by
  obtain ⟨k, hk⟩ := exists_lift hn
  have hsm := E.smooth_gauss d G
  have h1 := ((hv.isVal hn) k hk).const_mul ((d * Y.toBlocks₁₁.trace : ℝ) : ℂ)
  refine h1.unique ((Move.hasVal_sum hl hv hn hk).congr fun x hx => ?_)
  have hx' := hl.mem_dom (mem_orth.1 hx)
  rw [dens_eq, densOf, densOf, mul_left_comm]
  congr 1
  rw [insPow_congr hsm.isOpen (fun y hy => C.gauss_eq hy) k hx']
  simp only [hY, Matrix.mul_zero, transpose_zero, Matrix.zero_mul, trace_zero, add_zero]
  exact congrFun (insPow_const_mul _ _ k) _

end QED.DimReg.GramForm
