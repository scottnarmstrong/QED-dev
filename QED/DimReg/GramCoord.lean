/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GramSmooth
public import QED.DimReg.GaussMove

/-!
# Multiplication of the density by a variable, with several external momenta

`densOf g n k f` is the density of the label `n`, lifted by the orders `k`, for a function `f` in
place of `gauss`.

* `hasVal_insPoly`: a polynomial in the derivatives of `gauss` lowers the powers of the label;
* `hasVal_coord`: multiplication of the function by the variable `y h` raises the power `n h` by
  one and gives the factor `n h`, for the lines and for the numerators;
* `polyVal_linear`: the combination of values which belongs to a linear polynomial.
-/

@[expose] public section

open Matrix Set QED.DimReg.Sector QED.DimReg.DilVal QED.DimReg.F3cJet QED.DimReg.ThreeLoop
open QED.DimReg.GaussForm (Off Lift exists_lift densOf weight_raise)

namespace QED.DimReg.GramForm

variable {L X K N : ℕ}

theorem dens_eq (E : GramForm L X K) (g : Fin N ↪ Fin K) (d : ℝ) (G : Matrix (Fin X) (Fin X) ℝ)
    (n : Fin K → ℤ) (k : Fin K → ℕ) :
    E.dens g d G n k = densOf g n k fun y => (E.gauss d G y : ℂ) := rfl

variable {E : GramForm L X K} {g : Fin N ↪ Fin K} {d : ℝ} {G : Matrix (Fin X) (Fin X) ℝ}
  {n : Fin K → ℤ} {k : Fin K → ℕ}

/-- A polynomial in the derivatives of `gauss` lowers the powers of the label. -/
theorem hasVal_insPoly (hl : E.Lines g) (hv : E.Valued g d G) (hn : Off g n)
    (hk : Lift g n k) (q : MvPolynomial (Fin K) ℝ) :
    HasVal (densOf g n k fun y => insPoly (fun y => (E.gauss d G y : ℂ)) y q)
      (E.polyVal g d G n q) := by
  have hsm := E.smooth_gauss d G
  have h0 (f : (Fin K → ℝ) → ℂ) (y : Fin K → ℝ) (α : Fin K →₀ ℕ) :
      insPoly f y (MvPolynomial.monomial α 1) = insPow (fun b => α b) f y := by
    rw [insPoly_monomial, Complex.ofReal_one, one_mul]
  -- the derivatives of the combination
  have h1 (y : Fin K → ℝ) (hy : y ∈ E.dom) :
      insPow k (fun y => insPoly (fun y => (E.gauss d G y : ℂ)) y q) y =
        ∑ α ∈ q.support, (q.coeff α : ℂ) *
          insPow (fun b => k b + α b) (fun y => (E.gauss d G y : ℂ)) y := by
    let κ : Fin K →₀ ℕ := Finsupp.equivFunOnFinite.symm k
    have h2 : insPow k (fun y => insPoly (fun y => (E.gauss d G y : ℂ)) y q) y =
        insPoly (fun y => (E.gauss d G y : ℂ)) y (MvPolynomial.monomial κ 1 * q) := by
      refine insPow_induction (ι := Unit) (p := fun k F => ∀ y ∈ E.dom, F () y =
        insPoly (fun y => (E.gauss d G y : ℂ)) y
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k) 1 * q))
        (fun k i F hF y hy => ?_)
        (f := fun _ y => insPoly (fun y => (E.gauss d G y : ℂ)) y q) (fun y _ => ?_) k y hy
      · refine (Smooth.ins_congr hsm.isOpen (fun y hy => hF y hy) i hy).trans ?_
        rw [hsm.ins_insPoly _ i hy, ← mul_assoc, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial]
        have e : Finsupp.single i 1 + Finsupp.equivFunOnFinite.symm k =
            Finsupp.equivFunOnFinite.symm (k + Pi.single i 1) := by
          ext b
          simp [Finsupp.single_apply, Pi.single_apply, eq_comm, add_comm]
        rw [e, one_mul]
      · have e : Finsupp.equivFunOnFinite.symm (0 : Fin K → ℕ) = 0 := by ext; simp
        rw [e]
        simp
    rw [h2]
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff q]
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [MvPolynomial.monomial_mul_monomial, one_mul, insPoly_monomial]
    rfl
  refine HasVal.congr (HasVal.finset_sum _ fun α _ => HasVal.const_mul _
    (hv.isVal (n := fun b => n b - α b) (fun b hb => ?_) (fun b => k b + α b)
      ⟨fun i => ?_, fun b hb => ?_⟩)) fun x hx => ?_
  · have := hn b hb
    change n b - (α b : ℤ) ≤ 0
    omega
  · have := hk.one_le i
    push_cast
    omega
  · have := hk.off b hb
    push_cast
    omega
  · rw [densOf, h1 _ (hl.mem_dom (mem_orth.1 hx)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have h5 (i : Fin N) : n (g i) - α (g i) + ((k (g i) + α (g i) : ℕ) : ℤ) =
        n (g i) + k (g i) := by push_cast; ring
    have h6 (i : Fin N) : ((n (g i) - α (g i) : ℤ) : ℂ) + ((k (g i) + α (g i) : ℕ) : ℂ) =
        n (g i) + k (g i) := by push_cast; ring
    simp only [dens, h5, h6]
    ring

/-- **Multiplication by a variable** raises the power and gives the factor `n h`. -/
theorem hasVal_coord (hl : E.Lines g) (hv : E.Valued g d G) (hn : Off g n)
    (hk : Lift g n k) (h : Fin K) (q : MvPolynomial (Fin K) ℝ) :
    HasVal (densOf g n k fun y => (y h : ℂ) * insPoly (fun y => (E.gauss d G y : ℂ)) y q)
      (n h * E.polyVal g d G (n + Pi.single h 1) q) := by
  have hsm := (E.smooth_gauss d G).insPoly q
  set f : (Fin K → ℝ) → ℂ := fun y => insPoly (fun y => (E.gauss d G y : ℂ)) y q
  have h1 (x : Fin N → ℝ) (hx : x ∈ orth (Fin N)) :
      densOf g n k (fun y => (y h : ℂ) * f y) x =
        (∏ i, (x i : ℂ) ^ (n (g i) + k (g i) - 1) * (Complex.Gamma (n (g i) + k (g i)))⁻¹) *
          ((mellinZeroExtend g x h : ℂ) * insPow k f (mellinZeroExtend g x) -
            k h * insPow (k - Pi.single h 1) f (mellinZeroExtend g x)) := by
    rw [densOf, hsm.insPow_mul_coord k h (hl.mem_dom (mem_orth.1 hx))]
  by_cases hh : h ∈ range g
  · obtain ⟨j, rfl⟩ := hh
    have ho : Off g (n + Pi.single (g j) 1) := fun b hb => by
      have : b ≠ g j := fun e => hb ⟨j, e.symm⟩
      simpa [this] using hn b hb
    have h2 := (hasVal_insPoly hl hv ho (k := k) ⟨fun i => by
      have := hk.one_le i
      by_cases hi : g i = g j
      · rw [hi] at this ⊢
        simp only [Pi.add_apply, Pi.single_eq_same]; omega
      · simpa [hi] using this, fun b hb => by
      have : b ≠ g j := fun e => hb ⟨j, e.symm⟩
      simpa [this] using hk.off b hb⟩ q).const_mul (n (g j) + k (g j) : ℂ)
    by_cases h0 : k (g j) = 0
    · have h3 : (n (g j) : ℂ) = n (g j) + k (g j) := by rw [h0]; simp
      rw [h3]
      refine h2.congr fun x hx => ?_
      rw [h1 x hx, mellinZeroExtend_apply, densOf]
      have := weight_raise hk j hx
      rw [← h3] at this
      rw [h0, Nat.cast_zero, zero_mul, sub_zero]
      linear_combination -insPow k f (mellinZeroExtend g x) * this
    · have hle : 1 ≤ k (g j) := Nat.one_le_iff_ne_zero.2 h0
      have h3 (i : Fin K) : (n + Pi.single (g j) 1 : Fin K → ℤ) i +
          ((k - Pi.single (g j) 1 : Fin K → ℕ) i : ℤ) = n i + k i := by
        by_cases hi : i = g j
        · subst hi
          simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
        · simp [hi]
      have h3' (i : Fin K) : ((n + Pi.single (g j) 1 : Fin K → ℤ) i : ℂ) +
          ((k - Pi.single (g j) 1 : Fin K → ℕ) i : ℂ) = n i + k i := by exact_mod_cast h3 i
      have h4 := (hasVal_insPoly hl hv ho (k := k - Pi.single (g j) 1)
        ⟨fun i => by rw [h3]; exact hk.one_le i, fun b hb => by rw [h3]; exact hk.off b hb⟩
        q).const_mul (-(k (g j)) : ℂ)
      have h5 := h2.add h4
      rw [← add_mul, add_neg_cancel_right] at h5
      refine h5.congr fun x hx => ?_
      rw [h1 x hx, mellinZeroExtend_apply, densOf, densOf]
      have := weight_raise hk j hx
      simp only [h3, h3']
      linear_combination -insPow k f (mellinZeroExtend g x) * this
  · have h2 := hk.off h hh
    by_cases h0 : k h = 0
    · have h3 : n h = 0 := by omega
      rw [h3, Int.cast_zero, zero_mul]
      refine HasVal.zero.congr fun x hx => ?_
      rw [h1 x hx, mellinZeroExtend_off _ _ hh, h0]
      simp
    · have ho : Off g (n + Pi.single h 1) := fun b hb => by
        by_cases hb' : b = h
        · subst hb'
          simp only [Pi.add_apply, Pi.single_eq_same]; omega
        · simpa [hb'] using hn b hb
      have h3 (i : Fin K) : (n + Pi.single h 1 : Fin K → ℤ) i +
          ((k - Pi.single h 1 : Fin K → ℕ) i : ℤ) = n i + k i := by
        by_cases hi : i = h
        · subst hi
          simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
        · simp [hi]
      have h3' (i : Fin K) : ((n + Pi.single h 1 : Fin K → ℤ) i : ℂ) +
          ((k - Pi.single h 1 : Fin K → ℕ) i : ℂ) = n i + k i := by exact_mod_cast h3 i
      have h4 := (hasVal_insPoly hl hv ho (k := k - Pi.single h 1)
        ⟨fun i => by rw [h3]; exact hk.one_le i, fun b hb => by rw [h3]; exact hk.off b hb⟩
        q).const_mul (n h : ℂ)
      refine h4.congr fun x hx => ?_
      have h5 : (n h : ℂ) = -(k h : ℂ) := by exact_mod_cast (show n h = -(k h : ℤ) by omega)
      rw [h1 x hx, mellinZeroExtend_off _ _ hh, densOf, h5]
      simp only [h3, h3']
      push_cast
      ring

/-- The combination of values as a linear functional. -/
theorem polyVal_eq (n : Fin K → ℤ) (q : MvPolynomial (Fin K) ℝ) : E.polyVal g d G n q =
    (MvPolynomial.basisMonomials (Fin K) ℝ).constr ℝ (fun α => E.val g d G fun b => n b - α b)
      q := by
  have h1 (α : Fin K →₀ ℕ) (r : ℝ) : (MvPolynomial.basisMonomials (Fin K) ℝ).constr ℝ
      (fun α => E.val g d G fun b => n b - α b) (MvPolynomial.monomial α r) =
        (r : ℂ) * E.val g d G fun b => n b - α b := by
    have h := (MvPolynomial.basisMonomials (Fin K) ℝ).constr_basis ℝ
      (fun α => E.val g d G fun b => n b - α b) α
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
    E.polyVal g d G n (∑ b, MvPolynomial.C (a b) * MvPolynomial.X b + MvPolynomial.C r) =
      ∑ b, (a b : ℂ) * E.val g d G (n - Pi.single b 1) + r * E.val g d G n := by
  classical
  have h1 (α : Fin K →₀ ℕ) (r : ℝ) : E.polyVal g d G n (MvPolynomial.monomial α r) =
      (r : ℂ) * E.val g d G fun b => n b - α b := by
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

end QED.DimReg.GramForm
