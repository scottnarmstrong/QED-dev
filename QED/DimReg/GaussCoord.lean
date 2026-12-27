/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussSmooth

/-!
# Multiplication of the density by a variable

`densOf g n k f` is the density of the label `n`, lifted by the orders `k`, for a function `f` in
place of `gauss`. Multiplication of the function by the variable `y h` raises the power `n h` by
one and gives the factor `n h` (`GaussForm.hasVal_coord`), for the lines and for the numerators.
-/

@[expose] public section

open Matrix Set QED.DimReg.Sector QED.DimReg.DilVal QED.DimReg.F3cJet QED.DimReg.ThreeLoop

namespace QED.DimReg.GaussForm

variable {L K N : ℕ}

/-- The density of the label `n` for the function `f`. -/
noncomputable def densOf (g : Fin N ↪ Fin K) (n : Fin K → ℤ) (k : Fin K → ℕ)
    (f : (Fin K → ℝ) → ℂ) (x : Fin N → ℝ) : ℂ :=
  (∏ i, (x i : ℂ) ^ (n (g i) + k (g i) - 1) * (Complex.Gamma (n (g i) + k (g i)))⁻¹) *
    insPow k f (mellinZeroExtend g x)

theorem dens_eq (E : GaussForm L K) (g : Fin N ↪ Fin K) (d s : ℝ) (n : Fin K → ℤ)
    (k : Fin K → ℕ) : E.dens g d s n k = densOf g n k fun y => (E.gauss d s y : ℂ) := rfl

variable {E : GaussForm L K} {g : Fin N ↪ Fin K} {d s : ℝ} {n : Fin K → ℤ} {k : Fin K → ℕ}

theorem insPow_congr {Ω : Set (Fin K → ℝ)} (h : IsOpen Ω) {f f' : (Fin K → ℝ) → ℂ}
    (e : EqOn f f' Ω) (k : Fin K → ℕ) : EqOn (insPow k f) (insPow k f') Ω :=
  insPow_induction (ι := Bool) (p := fun _ F => EqOn (F true) (F false) Ω)
    (fun _ i _ hF => Smooth.ins_congr h hF i) (f := fun b => bif b then f else f') e k

/-- A polynomial in the derivatives of `gauss` lowers the powers of the label. -/
theorem hasVal_insPoly (hl : E.Lines g s) (hv : E.Valued g d s) (hn : Off g n)
    (hk : Lift g n k) (q : MvPolynomial (Fin K) ℝ) :
    HasVal (densOf g n k fun y => insPoly (fun y => (E.gauss d s y : ℂ)) y q)
      (E.polyVal g d s n q) := by
  have hsm := E.smooth_gauss d s
  have h0 (f : (Fin K → ℝ) → ℂ) (y : Fin K → ℝ) (α : Fin K →₀ ℕ) :
      insPoly f y (MvPolynomial.monomial α 1) = insPow (fun b => α b) f y := by
    rw [insPoly_monomial, Complex.ofReal_one, one_mul]
  -- the derivatives of the combination
  have h1 (y : Fin K → ℝ) (hy : y ∈ E.dom) :
      insPow k (fun y => insPoly (fun y => (E.gauss d s y : ℂ)) y q) y =
        ∑ α ∈ q.support, (q.coeff α : ℂ) *
          insPow (fun b => k b + α b) (fun y => (E.gauss d s y : ℂ)) y := by
    let κ : Fin K →₀ ℕ := Finsupp.equivFunOnFinite.symm k
    have h2 : insPow k (fun y => insPoly (fun y => (E.gauss d s y : ℂ)) y q) y =
        insPoly (fun y => (E.gauss d s y : ℂ)) y (MvPolynomial.monomial κ 1 * q) := by
      refine insPow_induction (ι := Unit) (p := fun k F => ∀ y ∈ E.dom, F () y =
        insPoly (fun y => (E.gauss d s y : ℂ)) y
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k) 1 * q))
        (fun k i F hF y hy => ?_)
        (f := fun _ y => insPoly (fun y => (E.gauss d s y : ℂ)) y q) (fun y _ => ?_) k y hy
      · refine (Smooth.ins_congr hsm.isOpen (fun y hy => hF y hy) i hy).trans ?_
        rw [hsm.ins_insPoly _ i hy, ← mul_assoc, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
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

/-- The weight of a density with one power raised. -/
theorem weight_raise (hk : Lift g n k) (j : Fin N) {x : Fin N → ℝ} (hx : x ∈ orth (Fin N)) :
    (x j : ℂ) * ∏ i, (x i : ℂ) ^ (n (g i) + k (g i) - 1) *
        (Complex.Gamma (n (g i) + k (g i)))⁻¹ =
      (n (g j) + k (g j)) *
        ∏ i, (x i : ℂ) ^ ((n + Pi.single (g j) 1 : Fin K → ℤ) (g i) + k (g i) - 1) *
        (Complex.Gamma ((n + Pi.single (g j) 1 : Fin K → ℤ) (g i) + k (g i)))⁻¹ := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ← mul_assoc,
    ← mul_assoc (n (g j) + k (g j) : ℂ)]
  congr 1
  · have h1 := hk.one_le j
    have h0 : (n (g j) + k (g j) : ℂ) ≠ 0 := by
      exact_mod_cast (show n (g j) + k (g j) ≠ 0 by omega)
    have hx0 : (x j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (mem_orth.1 hx j).ne'
    have h2 : ((n + Pi.single (g j) 1 : Fin K → ℤ) (g j) : ℂ) + k (g j) =
        n (g j) + k (g j) + 1 := by
      simp only [Pi.add_apply, Pi.single_eq_same]; push_cast; ring
    have h3 : (n + Pi.single (g j) 1 : Fin K → ℤ) (g j) + k (g j) - 1 =
        n (g j) + k (g j) - 1 + 1 := by
      simp only [Pi.add_apply, Pi.single_eq_same]; ring
    rw [h2, h3, zpow_add_one₀ hx0, Complex.Gamma_add_one _ h0, mul_inv]
    field_simp
  · refine Finset.prod_congr rfl fun i hi => ?_
    have : g i ≠ g j := g.injective.ne (Finset.ne_of_mem_erase hi)
    simp [this]

/-- **Multiplication by a variable** raises the power and gives the factor `n h`. -/
theorem hasVal_coord (hl : E.Lines g s) (hv : E.Valued g d s) (hn : Off g n)
    (hk : Lift g n k) (h : Fin K) (q : MvPolynomial (Fin K) ℝ) :
    HasVal (densOf g n k fun y => (y h : ℂ) * insPoly (fun y => (E.gauss d s y : ℂ)) y q)
      (n h * E.polyVal g d s (n + Pi.single h 1) q) := by
  have hsm := (E.smooth_gauss d s).insPoly q
  set f : (Fin K → ℝ) → ℂ := fun y => insPoly (fun y => (E.gauss d s y : ℂ)) y q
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

end QED.DimReg.GaussForm
