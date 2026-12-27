/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GramPoly
public import QED.DimReg.GaussSplitZero
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Lines and scalar products as the variables of a form

Given lines with the momenta `u i` and the constants `m i`, the form `uni u m` has these lines and,
as numerators, all scalar products of two momenta. The square of the external momentum is the
number `-1` and not a variable.

* `Pair`, `Pol`: the scalar products and the polynomials in them; `dotP`, `quadP`;
* `lineP`: a line as a polynomial in the scalar products;
* `word u m d n q`: the combination of values for the powers `n` of the lines and the numerator `q`;
* `word_line_mul`: **a line in the numerator cancels**.
-/

@[expose] public section

open Matrix Set QED.DimReg.Sector QED.DimReg.DilVal QED.DimReg.F3cJet QED.DimReg.ThreeLoop
open QED.DimReg.LineCone QED.DimReg.GaussForm
open QED.DimReg.TwoLoopSESector (Irr)
open MvPolynomial (X C monomial rename)

namespace QED.DimReg.Frac

variable {L N K : ℕ}

/-! ### Scalar products -/

/-- The pairs of momenta, without the square of the external momentum. -/
abbrev Pair (L : ℕ) := {p : Fin (L + 1) × Fin (L + 1) // p.1 ≤ p.2 ∧ p.1 ≠ Fin.last L}

/-- The polynomials in the scalar products. -/
abbrev Pol (L : ℕ) := MvPolynomial (Pair L) ℝ

/-- The scalar product of two momenta. The square of the external momentum is `-1`. -/
noncomputable def dotP (a b : Fin (L + 1)) : Pol L :=
  if h : a = Fin.last L ∧ b = Fin.last L then C (-1) else
    X ⟨(min a b, max a b), min_le_max, fun e => h
      ⟨top_le_iff.1 (e.ge.trans (min_le_left a b)), top_le_iff.1 (e.ge.trans (min_le_right a b))⟩⟩

theorem dotP_comm (a b : Fin (L + 1)) : dotP a b = dotP b a := by
  simp only [dotP, and_comm (a := a = Fin.last L), min_comm a b, max_comm a b]

theorem dotP_last : dotP (Fin.last L) (Fin.last L) = C (-1) := by simp [dotP]

theorem dotP_pair (p : Pair L) : dotP p.1.1 p.1.2 = X p := by
  obtain ⟨⟨a, b⟩, h1, h2⟩ := p
  rw [dotP, dite_eq_right fun h => h2 h.1]
  congr 1
  exact Subtype.ext (Prod.ext (min_eq_left h1) (max_eq_right h1))

/-- The quadratic form of a matrix in the momenta. -/
noncomputable def quadP (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) : Pol L :=
  ∑ a, ∑ b, C (Q a b) * dotP a b

theorem quadP_add (Q R : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) :
    quadP (Q + R) = quadP Q + quadP R := by
  simp only [quadP, Matrix.add_apply, MvPolynomial.C_add, add_mul, Finset.sum_add_distrib]

/-- A sum over two momenta as a sum over pairs. -/
theorem sum_pair {V : Type*} [AddCommMonoid V] (F : Fin (L + 1) → Fin (L + 1) → V) :
    ∑ a, ∑ b, F a b = ∑ p : Pair L, (F p.1.1 p.1.2 + if p.1.1 = p.1.2 then 0 else F p.1.2 p.1.1) +
      F (Fin.last L) (Fin.last L) := by
  classical
  have h1 (G : Fin (L + 1) × Fin (L + 1) → V) : ∑ p : Pair L, G p.1 =
      ∑ p with p.1 ≤ p.2 ∧ p.1 ≠ Fin.last L, G p :=
    (Finset.sum_subtype _ (fun p => by simp) G).symm
  rw [← Fintype.sum_prod_type', Finset.sum_add_distrib, h1 fun p => F p.1 p.2,
    h1 fun p => if p.1 = p.2 then 0 else F p.2 p.1, add_right_comm]
  have h2 : ∑ p : Fin (L + 1) × Fin (L + 1) with p.1 ≤ p.2 ∧ p.1 ≠ Fin.last L, F p.1 p.2 +
      F (Fin.last L) (Fin.last L) = ∑ p : Fin (L + 1) × Fin (L + 1) with p.1 ≤ p.2, F p.1 p.2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun p : Fin (L + 1) ×
      Fin (L + 1) => p.1 ≤ p.2) fun p => p.1 ≠ Fin.last L, Finset.filter_filter]
    congr 1
    rw [Finset.sum_eq_single_of_mem (Fin.last L, Fin.last L) (by simp)]
    rintro ⟨a, b⟩ hp h
    simp only [Finset.filter_filter, ne_eq, not_not, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp
    exact absurd (Prod.ext hp.2 (top_le_iff.1 (hp.2.ge.trans hp.1))) h
  have h3 : ∑ p : Fin (L + 1) × Fin (L + 1) with p.1 ≤ p.2 ∧ p.1 ≠ Fin.last L,
      (if p.1 = p.2 then 0 else F p.2 p.1) =
        ∑ p : Fin (L + 1) × Fin (L + 1) with ¬ p.1 ≤ p.2, F p.1 p.2 := by
    rw [← Finset.sum_filter_ne_zero, ← Finset.sum_filter_ne_zero
      (s := Finset.univ.filter fun p : Fin (L + 1) × Fin (L + 1) => ¬ p.1 ≤ p.2)]
    refine Finset.sum_bij' (fun p _ => (p.2, p.1)) (fun p _ => (p.2, p.1)) ?_ ?_
      (fun _ _ => rfl) (fun _ _ => rfl) ?_
    · rintro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, ite_eq_left_iff,
        Classical.not_imp] at h ⊢
      exact ⟨fun h' => h.2.1 (le_antisymm h.1.1 h'), h.2.2⟩
    · rintro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, ite_eq_left_iff,
        Classical.not_imp] at h ⊢
      have h' : b < a := not_le.1 h.1
      exact ⟨⟨h'.le, (h'.trans_le (Fin.le_last _)).ne⟩, h'.ne, h.2⟩
    · rintro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, ite_eq_left_iff,
        Classical.not_imp] at h
      exact ite_eq_right h.2.1
  rw [h2, h3, Finset.sum_filter_add_sum_filter_not]

/-- The matrix of a scalar product. -/
noncomputable def symUnit (p : Pair L) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ :=
  (1 / 2 : ℝ) • (single p.1.1 p.1.2 1 + single p.1.2 p.1.1 1)

theorem symUnit_symm (p : Pair L) : (symUnit p).IsSymm := by
  simp only [symUnit, IsSymm, transpose_smul, transpose_add, transpose_single]
  exact congrArg _ (add_comm _ _)

/-- The coefficient of a scalar product in a quadratic form. -/
noncomputable def coef (Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) (p : Pair L) : ℝ :=
  if p.1.1 = p.1.2 then Q p.1.1 p.1.2 else 2 * Q p.1.1 p.1.2

theorem eq_sum_coef {Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ} (hQ : Q.IsSymm) :
    Q = ∑ p, coef Q p • symUnit p + Q (Fin.last L) (Fin.last L) • extSq L := by
  conv_lhs => rw [matrix_eq_sum_single Q, sum_pair]
  congr 1
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [coef, symUnit]
    split_ifs with h
    · rw [h, add_zero, ← two_smul ℝ, smul_smul, smul_smul, smul_single, smul_eq_mul]
      congr 1
      ring
    · rw [hQ.apply p.1.1 p.1.2, smul_smul, smul_add, smul_single, smul_single]
      congr 2 <;> simp only [smul_eq_mul] <;> ring
  · simp [extSq, smul_single]

theorem quadP_eq {Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ} (hQ : Q.IsSymm) :
    quadP Q = ∑ p, C (coef Q p) * X p + C (-Q (Fin.last L) (Fin.last L)) := by
  rw [quadP, sum_pair]
  congr 1
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [coef]
    split_ifs with h
    · rw [add_zero, dotP_pair]
    · rw [hQ.apply p.1.1 p.1.2, dotP_comm p.1.2, dotP_pair, ← add_mul,
        ← MvPolynomial.C_add, two_mul]
  · rw [dotP_last, ← MvPolynomial.C_mul, mul_neg_one]

/-! ### The form -/

/-- The scalar products in some order. -/
noncomputable def pairs (L : ℕ) : Fin (Fintype.card (Pair L)) ≃ Pair L := (Fintype.equivFin _).symm

/-- **The form of the lines** `u` with the constants `m`, and all scalar products. -/
noncomputable def uni (u : Fin N → Fin (L + 1) → ℝ) (m : Fin N → ℝ) :
    GaussForm L (N + Fintype.card (Pair L)) where
  B := Fin.addCases (fun i => vecMulVec (u i) (u i)) fun j => symUnit (pairs L j)
  m := Fin.addCases m fun _ => 0

/-- The lines of `uni`. -/
def uniLines (L N : ℕ) : Fin N ↪ Fin (N + Fintype.card (Pair L)) := Fin.castAddEmb _

/-- The variable of a scalar product. -/
noncomputable def pairVar (p : Pair L) : Fin (N + Fintype.card (Pair L)) :=
  Fin.natAdd N ((pairs L).symm p)

/-- **What is needed of the lines**, so that all labels have values. -/
structure Shell (u : Fin N → Fin (L + 1) → ℝ) (m : Fin N → ℝ) : Prop where
  on : OnShell u m
  signs : Signs u m
  base : ∃ b, IsBase (loopPart u) b

variable {u : Fin N → Fin (L + 1) → ℝ} {m : Fin N → ℝ} {d : ℝ}

@[simp] theorem uni_line (i : Fin N) : (uni u m).B (uniLines L N i) = vecMulVec (u i) (u i) := by
  simp [uni, uniLines]

@[simp] theorem uni_mass (i : Fin N) : (uni u m).m (uniLines L N i) = m i := by
  simp [uni, uniLines]

@[simp] theorem uni_pair (p : Pair L) : (uni u m).B (pairVar p) = symUnit p := by
  simp [uni, pairVar]

@[simp] theorem uni_pair_mass (p : Pair L) : (uni u m).m (pairVar p) = 0 := by
  simp [uni, pairVar]

theorem uni_symm (h) : ((uni u m).B h).IsSymm := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) h
  · simp [uni, IsSymm, transpose_vecMulVec]
  · simpa [uni] using symUnit_symm _

/-- A sum over the variables of the form. -/
theorem sum_uni {V : Type*} [AddCommMonoid V] (F : Fin (N + Fintype.card (Pair L)) → V) :
    ∑ h, F h = ∑ i, F (uniLines L N i) + ∑ p, F (pairVar p) := by
  rw [Fin.sum_univ_add, ← (pairs L).symm.sum_comp]
  rfl

theorem pairVar_notMem (p : Pair L) : pairVar p ∉ range (uniLines L N) := fun ⟨i, hi⟩ => by
  have h1 := congrArg Fin.val hi
  have h2 : (uniLines L N i).val = i := rfl
  have h3 : (pairVar (N := N) p).val = N + _ := rfl
  omega

theorem pairVar_injective : Function.Injective (pairVar (L := L) (N := N)) := fun _ _ h =>
  (pairs L).symm.injective (Fin.natAdd_injective _ _ h)

theorem eq_line_or_pair (h : Fin (N + Fintype.card (Pair L))) :
    (∃ i, h = uniLines L N i) ∨ ∃ p, h = pairVar p := by
  refine Fin.addCases (fun i => .inl ⟨i, rfl⟩) (fun j => .inr ⟨pairs L j, ?_⟩) h
  simp [pairVar]

theorem Shell.lines (h : Shell u m) (s : ℝ) : (uni u m).Lines (uniLines L N) s :=
  OnShell.lines (u := u) (by simpa using h.on) uni_symm uni_line h.base s

theorem Shell.valued (h : Shell u m) (hd : Irr d) : (uni u m).Valued (uniLines L N) d (-1) :=
  OnShell.valued hd (u := u) (by simpa using h.on) (by simpa using h.signs) uni_symm uni_line h.base

/-! ### Rules for the polynomial of a label -/

section PolyVal

variable {E : GaussForm L K} {g : Fin N ↪ Fin K} {s : ℝ} {n : Fin K → ℤ}

theorem polyVal_add (p q : MvPolynomial (Fin K) ℝ) :
    E.polyVal g d s n (p + q) = E.polyVal g d s n p + E.polyVal g d s n q := by
  simp only [polyVal_eq, map_add]

theorem polyVal_smul (r : ℝ) (q : MvPolynomial (Fin K) ℝ) :
    E.polyVal g d s n (r • q) = r • E.polyVal g d s n q := by
  simp only [polyVal_eq, map_smul]

theorem polyVal_monomial (α : Fin K →₀ ℕ) (r : ℝ) :
    E.polyVal g d s n (monomial α r) = r * E.val g d s fun b => n b - α b := by
  classical
  by_cases hr : r = 0
  · simp [hr, polyVal]
  · rw [polyVal, MvPolynomial.support_monomial, ite_eq_right hr, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, ite_eq_left rfl]

/-- A variable in the numerator lowers its power. -/
theorem polyVal_X_mul (b : Fin K) (q : MvPolynomial (Fin K) ℝ) :
    E.polyVal g d s n (X b * q) = E.polyVal g d s (n - Pi.single b 1) q := by
  classical
  induction q using MvPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, polyVal_add, polyVal_add, hp, hq]
  | monomial α r =>
    rw [X, MvPolynomial.monomial_mul_monomial, one_mul, polyVal_monomial, polyVal_monomial]
    congr 2
    funext c
    simp only [Finsupp.add_apply, Finsupp.single_apply, Pi.sub_apply, Pi.single_apply, eq_comm]
    split_ifs <;> push_cast <;> ring

/-- Polynomials whose operators agree on `gauss` give the same value. -/
theorem polyVal_congr (hl : E.Lines g s) (hv : E.Valued g d s) (hn : Off g n)
    {p q : MvPolynomial (Fin K) ℝ} (h : ∀ y ∈ E.dom, F3cJet.insPoly (fun y =>
      (E.gauss d s y : ℂ)) y p = F3cJet.insPoly (fun y => (E.gauss d s y : ℂ)) y q) :
    E.polyVal g d s n p = E.polyVal g d s n q := by
  obtain ⟨k, hk⟩ := exists_lift hn
  refine (hasVal_insPoly hl hv hn hk p).unique
    ((hasVal_insPoly hl hv hn hk q).congr fun x hx => ?_)
  rw [densOf, densOf, insPow_congr E.isOpen_dom (fun y hy => h y hy) k (hl.mem_dom (mem_orth.1 hx))]

/-- **A linear relation between the forms of the variables** is a relation between the first
derivatives of `gauss`. -/
theorem insPoly_relation {β : Fin K → ℝ} {e : ℝ} (h : ∑ b, β b • E.B b = e • extSq L)
    {y : Fin K → ℝ} (hy : y ∈ E.dom) :
    F3cJet.insPoly (fun y => (E.gauss d s y : ℂ)) y (∑ b, C (β b) * X b) =
      F3cJet.insPoly (fun y => (E.gauss d s y : ℂ)) y (C (∑ b, β b * E.m b + s * e)) := by
  set f : (Fin K → ℝ) → ℂ := fun y => (E.gauss d s y : ℂ)
  have hsm : Smooth E.dom f := E.smooth_gauss d s
  set c : ℝ := ∑ b, β b * E.m b + s * e
  have h1 (t : ℝ) : f (y + t • β) = ((Real.exp (-(t * c)) : ℝ) : ℂ) * f y := by
    have h2 : E.Q (y + t • β) = E.Q y + (t * e) • extSq L := by
      rw [mul_smul, ← h, Finset.smul_sum]
      simp only [GaussForm.Q, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
        Finset.sum_add_distrib, mul_smul]
    have h3 : ∑ b, (y + t • β) b * E.m b = ∑ b, y b * E.m b + t * ∑ b, β b * E.m b := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum]
    simp only [f, gauss, h2, h3, loopBlock_add_ext, schur_add_ext, c]
    rw [← Complex.ofReal_mul, mul_left_comm, ← Real.exp_add]
    congr 3
    ring
  have h2 : HasDerivAt (fun t : ℝ => f (y + t • β)) (fderiv ℝ f y β) 0 := by
    have h3 : HasDerivAt (fun t : ℝ => y + t • β) β 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const β).const_add y
    have h4 : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • β) := by
      rw [zero_smul, add_zero]; exact (hsm.differentiableAt hy).hasFDerivAt
    exact h4.comp_hasDerivAt 0 h3
  have h3 : HasDerivAt (fun t : ℝ => ((Real.exp (-(t * c)) : ℝ) : ℂ) * f y) (-(c : ℂ) * f y) 0 := by
    have h4 : HasDerivAt (fun t : ℝ => Real.exp (-(t * c))) (-c) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const c).neg.exp
    simpa using h4.ofReal_comp.mul_const (f y)
  have h4 : fderiv ℝ f y β = -(c : ℂ) * f y :=
    h2.unique (h3.congr_of_eventuallyEq (.of_forall h1))
  have h5 (b : Fin K) : F3cJet.insPoly f y (C (β b) * X b) =
      -(β b : ℂ) * fderiv ℝ f y (Pi.single b 1) := by
    have h6 := hsm.ins_insPoly 1 b hy
    have h7 : (fun y => F3cJet.insPoly f y 1) = f := by
      funext y
      have := insPoly_monomial f y 0 1
      simp only [Finsupp.coe_zero, Pi.zero_apply, Complex.ofReal_one, one_mul] at this
      exact this.trans (congrFun (insPow_zero f) y)
    rw [h7, mul_one, hsm.ins_eq b hy] at h6
    rw [← MvPolynomial.smul_eq_C_mul, map_smul, ← h6, Complex.real_smul]
    ring
  have h8 : β = ∑ b, β b • Pi.single b (1 : ℝ) := by
    funext b
    simp [Finset.sum_apply, Pi.single_apply]
  have h9 : F3cJet.insPoly f y (C c) = c * f y := by
    rw [show (C c : MvPolynomial (Fin K) ℝ) = monomial 0 c from rfl, insPoly_monomial]
    congr 1
    exact congrFun (insPow_zero f) y
  rw [map_sum, h9, Finset.sum_congr rfl fun b _ => h5 b]
  conv_lhs at h4 => rw [h8]
  rw [map_sum] at h4
  simp only [map_smul, Complex.real_smul] at h4
  simp only [neg_mul, Finset.sum_neg_distrib] at h4 ⊢
  rw [h4, neg_neg]

/-- **A linear relation in front of a label.** -/
theorem polyVal_relation (hl : E.Lines g s) (hv : E.Valued g d s) (hn : Off g n)
    {β : Fin K → ℝ} {e : ℝ} (h : ∑ b, β b • E.B b = e • extSq L) (r : MvPolynomial (Fin K) ℝ) :
    E.polyVal g d s n (r * ∑ b, C (β b) * X b) =
      E.polyVal g d s n (r * C (∑ b, β b * E.m b + s * e)) := by
  refine polyVal_congr hl hv hn fun y hy => ?_
  exact insPoly_mul_congr (A := univ) (E.smooth_gauss d s)
    (by rw [MvPolynomial.supported_univ]; trivial) (fun y hy => insPoly_relation h hy.1) y
      ⟨hy, fun b hb => absurd (mem_univ b) hb⟩

end PolyVal

/-! ### Values of words -/

/-- A line as a polynomial in the scalar products. -/
noncomputable def lineP (u : Fin N → Fin (L + 1) → ℝ) (m : Fin N → ℝ) (i : Fin N) : Pol L :=
  quadP (vecMulVec (u i) (u i)) + C (m i)

/-- The powers `n` of the lines, without numerators. -/
noncomputable def lineLab (n : Fin N → ℤ) : Fin (N + Fintype.card (Pair L)) → ℤ :=
  Fin.addCases n fun _ => 0

@[simp] theorem lineLab_line (n : Fin N → ℤ) (i : Fin N) :
    lineLab n (uniLines L N i) = n i := by simp [lineLab, uniLines]

@[simp] theorem lineLab_pair (n : Fin N → ℤ) (p : Pair L) : lineLab n (pairVar p) = 0 := by
  simp [lineLab, pairVar]

theorem lineLab_off (n : Fin N → ℤ) : Off (uniLines L N) (lineLab n) := fun b hb => by
  rcases eq_line_or_pair b with ⟨i, rfl⟩ | ⟨p, rfl⟩
  · exact absurd ⟨i, rfl⟩ hb
  · simp

/-- **The combination of values** for the powers `n` of the lines and the numerator `q`. -/
noncomputable def word (u : Fin N → Fin (L + 1) → ℝ) (m : Fin N → ℝ) (d : ℝ) (n : Fin N → ℤ)
    (q : Pol L) : ℂ :=
  (uni u m).polyVal (uniLines L N) d (-1) (lineLab n) (rename pairVar q)

theorem word_add (n : Fin N → ℤ) (p q : Pol L) :
    word u m d n (p + q) = word u m d n p + word u m d n q := by
  simp only [word, map_add, polyVal_add]

theorem word_smul (n : Fin N → ℤ) (r : ℝ) (q : Pol L) :
    word u m d n (r • q) = r • word u m d n q := by
  simp only [word, map_smul, polyVal_smul]

/-- The quadratic form of a line as a combination of the scalar products. -/
theorem rename_quadP {Q : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ} (hQ : Q.IsSymm) :
    rename (pairVar (N := N)) (quadP Q) =
      ∑ p, C (coef Q p) * X (pairVar p) + C (-Q (Fin.last L) (Fin.last L)) := by
  simp [quadP_eq hQ]

/-- **A line in the numerator cancels** a power of this line. -/
theorem word_line_mul (h : Shell u m) (hd : Irr d) (n : Fin N → ℤ) (i : Fin N) (q : Pol L) :
    word u m d n (lineP u m i * q) = word u m d (n - Pi.single i 1) q := by
  classical
  have hQ : (vecMulVec (u i) (u i)).IsSymm := by simp [IsSymm, transpose_vecMulVec]
  let β : Fin (N + Fintype.card (Pair L)) → ℝ :=
    Fin.addCases (Pi.single i 1) fun j => -coef (vecMulVec (u i) (u i)) (pairs L j)
  have hβ1 (j : Fin N) : β (uniLines L N j) = Pi.single (M := fun _ => ℝ) i 1 j := by
    simp [β, uniLines]
  have hβ2 (p : Pair L) : β (pairVar p) = -coef (vecMulVec (u i) (u i)) p := by
    simp [β, pairVar]
  have h1 : ∑ b, β b • (uni u m).B b =
      vecMulVec (u i) (u i) (Fin.last L) (Fin.last L) • extSq L := by
    rw [sum_uni]
    simp only [hβ1, hβ2, uni_line, uni_pair, neg_smul, Finset.sum_neg_distrib]
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    exact sub_eq_of_eq_add' (eq_sum_coef hQ)
  have h2 := polyVal_relation (d := d) (h.lines (-1)) (h.valued hd) (lineLab_off n) h1
    (rename pairVar q)
  rw [sum_uni, sum_uni] at h2
  simp only [hβ1, hβ2, uni_mass, uni_pair_mass, Pi.single_apply, ite_mul, one_mul, zero_mul,
    mul_zero, Finset.sum_const_zero, add_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    apply_ite (C (σ := Fin (N + Fintype.card (Pair L))) (R := ℝ)), map_one, map_zero, map_neg,
    neg_mul, Finset.sum_neg_distrib] at h2
  have h3 : rename pairVar q * (∑ p, C (coef (vecMulVec (u i) (u i)) p) * X (pairVar p)) +
      rename pairVar q * C (m i + -vecMulVec (u i) (u i) (Fin.last L) (Fin.last L)) =
        rename (pairVar (N := N)) (lineP u m i * q) := by
    have h5 : rename (pairVar (N := N)) (lineP u m i) = _ := (map_add _ _ _).trans
      (congrArg₂ (· + ·) (rename_quadP (N := N) hQ) (MvPolynomial.rename_C _ _))
    rw [map_mul, h5, MvPolynomial.C_add]
    ring
  have h4 : lineLab (L := L) (n - Pi.single i 1) = lineLab n - Pi.single (uniLines L N i) 1 := by
    funext b
    rcases eq_line_or_pair b with ⟨j, rfl⟩ | ⟨p, rfl⟩
    · simp [Pi.single_apply]
    · have : pairVar (N := N) p ≠ uniLines L N i := fun e => pairVar_notMem p ⟨i, e.symm⟩
      simp [this]
  rw [word, ← h3, polyVal_add, ← h2, ← polyVal_add, word, h4, ← polyVal_X_mul]
  congr 1
  ring

end QED.DimReg.Frac

end
