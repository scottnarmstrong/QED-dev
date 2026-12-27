/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GramMove
public import QED.DimReg.GramSub
public import QED.DimReg.GaussShift
public import Mathlib.Algebra.MvPolynomial.Supported
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Polynomials in front of a label, for several external momenta

`GramForm.polyVal g d G n q` is the combination of values that a polynomial `q` in the variables
of the form describes.

* `polyVal_add`, `polyVal_sub`, `polyVal_C_mul`, `polyVal_X_mul`: rules for the polynomial. A
  factor `X b` lowers the power `n b` by one;
* `polyVal_congr`: two polynomials give the same value if their operators agree on `gauss` at the
  parameters of the label. These are the parameters which vanish at each `b` that is not a line and
  has the power `0`;
* `insPoly_mul_congr`: such an agreement stays true after multiplication by a polynomial in the
  other variables;
* `polyVal_of_subset`: fewer lines;
* `polyVal_rename`: values of a second form;
* `Move.insPoly_eq`: the identity of a change of the momenta with a polynomial.
-/

@[expose] public section

open Matrix Set QED.DimReg.Sector QED.DimReg.DilVal QED.DimReg.F3cJet QED.DimReg.ThreeLoop
open QED.DimReg.GaussForm (Off Lift exists_lift densOf)
open MvPolynomial (X C monomial pderiv rename supported)

namespace QED.DimReg

/-! ### Derivatives along a part of the variables -/

section Slice

variable {K : ℕ} {Ω : Set (Fin K → ℝ)} {A : Set (Fin K)} {F F' f : (Fin K → ℝ) → ℂ}

/-- The points of `Ω` whose coordinates outside `A` vanish. -/
def onlyOn (Ω : Set (Fin K → ℝ)) (A : Set (Fin K)) : Set (Fin K → ℝ) :=
  {y | y ∈ Ω ∧ ∀ b ∉ A, y b = 0}

theorem ins_congr_onlyOn (hΩ : IsOpen Ω) (h : EqOn F F' (onlyOn Ω A)) {a : Fin K} (ha : a ∈ A) :
    EqOn (ins a F) (ins a F') (onlyOn Ω A) := fun y hy => by
  have h1 : Filter.Tendsto (Function.update y a) (nhds (y a)) (nhds y) := by
    simpa using (continuous_const.update a continuous_id :
      Continuous (Function.update y a)).tendsto (y a)
  refine congrArg _ (Filter.EventuallyEq.deriv_eq
    ((h1.eventually (hΩ.mem_nhds hy.1)).mono fun r hr => h ⟨hr, fun b hb => ?_⟩))
  rw [Function.update_of_ne (fun e => hb (by rw [e]; exact ha))]
  exact hy.2 b hb

theorem insPow_congr_onlyOn (hΩ : IsOpen Ω) (h : EqOn F F' (onlyOn Ω A)) {k : Fin K → ℕ}
    (hk : ∀ b ∉ A, k b = 0) : EqOn (insPow k F) (insPow k F') (onlyOn Ω A) := by
  unfold insPow
  induction List.finRange K with
  | nil => exact h
  | cons i l ih =>
    simp only [List.foldr_cons]
    by_cases hi : i ∈ A
    · induction k i with
      | zero => exact ih
      | succ j ihj =>
        simp only [Function.iterate_succ_apply']
        exact ins_congr_onlyOn hΩ ihj hi
    · rw [hk i hi]
      exact ih

/-- **An agreement of two polynomials** in the operators stays true after multiplication by a
polynomial in the variables `A`. -/
theorem insPoly_mul_congr (hf : Smooth Ω f) {r p q : MvPolynomial (Fin K) ℝ}
    (hr : r ∈ supported ℝ A) (h : ∀ y ∈ onlyOn Ω A, insPoly f y p = insPoly f y q) :
    ∀ y ∈ onlyOn Ω A, insPoly f y (r * p) = insPoly f y (r * q) := by
  have hC (c : ℝ) (p : MvPolynomial (Fin K) ℝ) (y : Fin K → ℝ) :
      insPoly f y (algebraMap ℝ _ c * p) = c * insPoly f y p := by
    rw [← Algebra.smul_def, map_smul, Complex.real_smul]
  rw [supported] at hr
  induction hr using Algebra.adjoin_induction generalizing p q with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    intro y hy
    rw [← hf.ins_insPoly p a hy.1, ← hf.ins_insPoly q a hy.1]
    exact ins_congr_onlyOn hf.isOpen (fun y hy => h y hy) ha hy
  | algebraMap c => intro y hy; rw [hC, hC, h y hy]
  | add r s _ _ h1 h2 => intro y hy; rw [add_mul, add_mul, map_add, map_add, h1 h y hy, h2 h y hy]
  | mul r s _ _ h1 h2 => rw [mul_assoc, mul_assoc]; exact h1 (h2 h)

end Slice

namespace GramForm

variable {L Z K N M : ℕ} {E : GramForm L Z K} {g : Fin N ↪ Fin K} {d : ℝ}
  {G : Matrix (Fin Z) (Fin Z) ℝ} {n : Fin K → ℤ}

/-! ### Rules for the polynomial -/

theorem polyVal_add (p q : MvPolynomial (Fin K) ℝ) :
    E.polyVal g d G n (p + q) = E.polyVal g d G n p + E.polyVal g d G n q := by
  simp only [polyVal_eq, map_add]

theorem polyVal_sub (p q : MvPolynomial (Fin K) ℝ) :
    E.polyVal g d G n (p - q) = E.polyVal g d G n p - E.polyVal g d G n q := by
  simp only [polyVal_eq, map_sub]

theorem polyVal_C_mul (r : ℝ) (q : MvPolynomial (Fin K) ℝ) :
    E.polyVal g d G n (C r * q) = r * E.polyVal g d G n q := by
  rw [← MvPolynomial.smul_eq_C_mul]
  simp only [polyVal_eq, map_smul, Complex.real_smul]

theorem polyVal_zero : E.polyVal g d G n 0 = 0 := by simp [polyVal]

theorem polyVal_monomial (α : Fin K →₀ ℕ) (r : ℝ) :
    E.polyVal g d G n (monomial α r) = r * E.val g d G fun b => n b - α b := by
  classical
  by_cases hr : r = 0
  · simp [hr, polyVal]
  · rw [polyVal, MvPolynomial.support_monomial, ite_eq_right hr, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, ite_eq_left rfl]

theorem polyVal_one : E.polyVal g d G n 1 = E.val g d G n := by
  have h := polyVal_monomial (E := E) (g := g) (d := d) (G := G) (n := n) 0 1
  simpa using h

/-- **A factor `X b`** lowers the power `n b` by one. -/
theorem polyVal_X_mul (b : Fin K) (q : MvPolynomial (Fin K) ℝ) :
    E.polyVal g d G n (X b * q) = E.polyVal g d G (n - Pi.single b 1) q := by
  induction q using MvPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, polyVal_add, polyVal_add, hp, hq]
  | monomial α r =>
    rw [X, MvPolynomial.monomial_mul_monomial, one_mul, polyVal_monomial, polyVal_monomial]
    congr 2
    funext j
    by_cases hj : j = b
    · subst hj; simp; ring
    · simp [hj]

/-- **Two polynomials give the same value** if their operators agree on `gauss` at the parameters
of the label. -/
theorem polyVal_congr (hl : E.Lines g) (hv : E.Valued g d G) (hn : Off g n)
    {p q : MvPolynomial (Fin K) ℝ} (h : ∀ y ∈ onlyOn E.dom {b | b ∈ range g ∨ n b ≠ 0},
      insPoly (fun y => (E.gauss d G y : ℂ)) y p = insPoly (fun y => (E.gauss d G y : ℂ)) y q) :
    E.polyVal g d G n p = E.polyVal g d G n q := by
  obtain ⟨k, hk⟩ := exists_lift hn
  refine (hasVal_insPoly hl hv hn hk p).unique ((hasVal_insPoly hl hv hn hk q).congr
    fun x hx => ?_)
  rw [densOf, densOf]
  congr 1
  refine insPow_congr_onlyOn (E.smooth_gauss d G).isOpen (fun y hy => (h y hy).symm)
    (fun b hb => ?_) ⟨hl.mem_dom (mem_orth.1 hx), fun b hb => ?_⟩
  · simp only [mem_ofPred_eq, not_or, not_not] at hb
    have := hk.off b hb.1
    omega
  · simp only [mem_ofPred_eq, not_or, not_not] at hb
    exact mellinZeroExtend_off _ _ hb.1

/-- **Fewer lines**: the same value if the powers of the other lines are at most `0`. -/
theorem polyVal_of_subset {g' : Fin M ↪ Fin K} (hd : 0 < d) (hl : E.Lines g) (hv : E.Valued g d G)
    (hl' : E.Lines g') (hr : range g' ⊆ range g) (hn : Off g' n) (q : MvPolynomial (Fin K) ℝ) :
    E.polyVal g d G n q = E.polyVal g' d G n q := by
  refine Finset.sum_congr rfl fun α _ => congrArg _ (hv.val_sub hd hl hl' hr fun b hb => ?_).1
  have := hn b hb
  change n b - (α b : ℤ) ≤ 0
  omega

/-- The values of a second form, up to a factor, for a polynomial in some of the variables. -/
theorem polyVal_rename {L' Z' K' N' : ℕ} {E' : GramForm L' Z' K'} {g' : Fin N' ↪ Fin K'}
    {G' : Matrix (Fin Z') (Fin Z') ℝ} {n' : Fin K' → ℤ} {e : Fin K' → Fin K} {r : ℂ}
    (h : ∀ α : Fin K' →₀ ℕ, E.val g d G (fun b => n b - α.mapDomain e b) =
      E'.val g' d G' (fun b => n' b - α b) * r) (q : MvPolynomial (Fin K') ℝ) :
    E.polyVal g d G n (rename e q) = E'.polyVal g' d G' n' q * r := by
  induction q using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, polyVal_add, polyVal_add, hp, hq, add_mul]
  | monomial α c => rw [MvPolynomial.rename_monomial, polyVal_monomial, polyVal_monomial, h,
      mul_assoc]

/-! ### The identity of a move with a polynomial -/

variable {Y : Matrix (Fin L ⊕ Fin Z) (Fin L ⊕ Fin Z) ℝ}
  {c : Fin K → Fin K → ℝ} {e : Fin K → Matrix (Fin Z) (Fin Z) ℝ} {m : Fin K → ℝ}

/-- The derivative of the form `h` along a move, as a polynomial in the forms. -/
noncomputable def moveForm (G : Matrix (Fin Z) (Fin Z) ℝ) (c : Fin K → Fin K → ℝ)
    (e : Fin K → Matrix (Fin Z) (Fin Z) ℝ) (m : Fin K → ℝ) (h : Fin K) :
    MvPolynomial (Fin K) ℝ :=
  ∑ b, C (c h b) * X b + C ((G * e h).trace + m h)

theorem insPoly_moveForm (E : GramForm L Z K) (d : ℝ) (h : Fin K) {y : Fin K → ℝ}
    (hy : y ∈ E.dom) : insPoly (fun y => (E.gauss d G y : ℂ)) y (moveForm G c e m h) =
      ∑ b, (c h b : ℂ) * ins b (fun y => (E.gauss d G y : ℂ)) y +
        ((G * e h).trace + m h : ℝ) * E.gauss d G y := by
  have hsm := E.smooth_gauss d G
  have h1 (b : Fin K) : insPoly (fun y => (E.gauss d G y : ℂ)) y (X b) =
      ins b (fun y => (E.gauss d G y : ℂ)) y := by
    have h2 := hsm.ins_insPoly 1 b hy
    rw [mul_one] at h2
    rw [← h2]
    refine Smooth.ins_congr hsm.isOpen (fun y _ => ?_) b hy
    rw [show (1 : MvPolynomial (Fin K) ℝ) = monomial 0 1 from rfl, insPoly_monomial]
    simp only [Complex.ofReal_one, one_mul]
    exact congrFun (insPow_zero _) y
  rw [moveForm, map_add, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [← MvPolynomial.smul_eq_C_mul, map_smul, Complex.real_smul, h1]
  · rw [show (C ((G * e h).trace + m h) : MvPolynomial (Fin K) ℝ) =
      monomial 0 ((G * e h).trace + m h) from rfl, insPoly_monomial]
    exact congrArg _ (congrFun (insPow_zero _) y)

/-- **The identity of a move with a polynomial**: the exponent and the polynomial change, and
the volume gives the trace. -/
theorem Move.insPoly_eq (S : E.Move Y c e m) (hY : Y.toBlocks₂₂ = 0)
    (q : MvPolynomial (Fin K) ℝ) : ∀ y ∈ E.dom,
    ∑ h, (y h : ℂ) * insPoly (fun y => (E.gauss d G y : ℂ)) y (moveForm G c e m h * q) =
      insPoly (fun y => (E.gauss d G y : ℂ)) y (C (d * Y.toBlocks₁₁.trace) * q +
        ∑ h, pderiv h q * moveForm G c e m h) := by
  have hsm := E.smooth_gauss d G
  set f : (Fin K → ℝ) → ℂ := fun y => (E.gauss d G y : ℂ) with hf
  set δ := moveForm G c e m
  set τ := d * Y.toBlocks₁₁.trace
  have hC (c : ℝ) (p : MvPolynomial (Fin K) ℝ) (y : Fin K → ℝ) :
      insPoly f y (C c * p) = c * insPoly f y p := by
    rw [← MvPolynomial.smul_eq_C_mul, map_smul, Complex.real_smul]
  induction q using MvPolynomial.induction_on with
  | C r =>
    intro y hy
    have h1 : ∑ h, (y h : ℂ) * insPoly f y (δ h) = τ * f y := by
      have h2 := S.gauss_eq (d := d) (G := G) hy
      simp only [hY, Matrix.mul_zero, transpose_zero, Matrix.zero_mul, trace_zero,
        add_zero] at h2
      rw [← h2]
      exact Finset.sum_congr rfl fun h _ => congrArg _ (insPoly_moveForm E d h hy)
    have h3 : insPoly f y (C r) = r * f y := by
      rw [show (C r : MvPolynomial (Fin K) ℝ) = monomial 0 r from rfl, insPoly_monomial]
      exact congrArg _ (congrFun (insPow_zero _) y)
    simp only [MvPolynomial.pderiv_C, zero_mul, Finset.sum_const_zero, add_zero, hC, h3]
    simp only [mul_comm (δ _) (C r), hC, mul_left_comm _ (r : ℂ), ← Finset.mul_sum, h1]
  | add p q hp hq =>
    intro y hy
    simp only [mul_add, map_add, add_mul, Finset.sum_add_distrib, hp y hy, hq y hy]
    ring
  | mul_X p a hp =>
    intro y hy
    have h1 : ins a (fun y => ∑ h, (1 : ℂ) * ((y h : ℂ) * insPoly f y (δ h * p))) y =
        insPoly f y (X a * (C τ * p + ∑ h, pderiv h p * δ h)) := by
      rw [← hsm.ins_insPoly _ a hy]
      exact Smooth.ins_congr hsm.isOpen (fun y hy => by simpa only [one_mul] using hp y hy) a hy
    rw [ins_sum (Ω := E.dom) Finset.univ (fun _ => 1)
      (fun h _ => (hsm.insPoly (δ h * p)).mul_coord h) a hy] at h1
    simp only [one_mul, (hsm.insPoly _).ins_mul_coord a _ hy, hsm.ins_insPoly _ a hy,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1
    have h2 : C τ * (p * X a) + ∑ h, pderiv h (p * X a) * δ h =
        X a * (C τ * p + ∑ h, pderiv h p * δ h) + δ a * p := by
      have h3 : ∑ h, pderiv h (p * X a) * δ h = X a * ∑ h, pderiv h p * δ h + δ a * p := by
        simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, add_mul,
          Finset.sum_add_distrib, Finset.mul_sum]
        rw [add_comm]
        congr 1
        · exact Finset.sum_congr rfl fun h _ => by ring
        · rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb.symm]) (by simp)]
          simp [mul_comm]
      rw [h3]
      ring
    rw [h2, map_add, ← h1, sub_add_cancel]
    exact Finset.sum_congr rfl fun h _ => by rw [show δ h * (p * X a) = X a * (δ h * p) by ring]

end GramForm

end QED.DimReg
