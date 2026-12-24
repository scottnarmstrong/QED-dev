/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.F3cJetPoly
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Relabelling symmetries of families with numerators

At a label with one negative power `-r`, in a variable `a` in which the polynomial `P` has degree
one, the derivative `∂_a^r P ^ (-d/2)` has the single symbol `(∂_a P) ^ r s ^ r`. So `jetVal` is the
explicit sum `jetTermList` of values of the face family at nonnegative labels
(`JetFamily.jetVal_eq_list`). A relabelling that maps the list of one label to that of another, and
under which the values of the face family agree by `faceRelabelOk`, is a symmetry of `jetVal`
(`JetFamily.jetVal_eq_of_check`).
-/

@[expose] public section

open Complex Set MvPolynomial QED.DimReg QED.DimReg.Sector QED.Algebra.IBPCert
open QED.DimReg.ThreeLoop
open QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector (Irr poch)

namespace QED.DimReg.F3cJet

variable {N K : ℕ}

/-! ### Powers of a polynomial with vanishing derivative -/

theorem pderiv_jetPoly (P : ZPoly) (b : Fin K) :
    pderiv b (jetPoly K P) = jetPoly K (ZPoly.diff b P) := by
  rw [jetPoly, jetPoly, pderiv_map]
  congr 1
  exact MvPolynomial.funext fun y => by rw [eval_pderiv_toMv, jetPolyR_eval]

theorem jetPoly_mul (P Q : ZPoly) :
    jetPoly K (ZPoly.mul P Q) = jetPoly K P * jetPoly K Q := by
  rw [jetPoly, jetPoly, jetPoly, ← map_mul]
  congr 1
  exact MvPolynomial.funext fun y => by
    rw [map_mul, jetPolyR_eval, jetPolyR_eval, jetPolyR_eval, ZPoly.eval_mul]

theorem jetPoly_eq_zero {P : ZPoly} (h : ZPoly.isZeroB P = true) : jetPoly K P = 0 := by
  have : jetPolyR K P = 0 := MvPolynomial.funext fun y => by
    rw [jetPolyR_eval, ZPoly.eval_eq_zero_of_isZeroB h, map_zero]
  rw [jetPoly, this, map_zero]

/-- The power `Q ^ r` on exponent lists. -/
def jetPowZ (Q : ZPoly) : ℕ → ZPoly
  | 0 => [([], 1)]
  | r + 1 => ZPoly.mul (jetPowZ Q r) Q

theorem jetPoly_powZ (Q : ZPoly) (r : ℕ) : jetPoly K (jetPowZ Q r) = jetPoly K Q ^ r := by
  induction r with
  | zero => simp [jetPowZ, jetPoly, jetPolyR]
  | succ r ih => rw [jetPowZ, jetPoly_mul, ih, pow_succ]

/-- Repeated derivatives in a variable of degree one. -/
theorem jetPow_single_one {P : MvPolynomial (Fin K) ℂ} {a : Fin K}
    (h : pderiv a (pderiv a P) = 0) (r : ℕ) :
    jetPow P (Pi.single a r) 1 = jetC (pderiv a P ^ r) * jetS ^ r := by
  rw [jetPow_single]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, ih, jetDer_apply]
    have h0 : pderiv (some a) (jetC (pderiv a P ^ r) * jetS ^ r) = 0 := by
      simp only [Derivation.leibniz, Derivation.leibniz_pow, pderiv_jetC, h, smul_zero,
        pderiv_X_of_ne (Option.some_ne_none _).symm, map_zero, add_zero]
    rw [h0, zero_add]
    simp only [jetC, map_pow]
    ring

/-! ### Symbols of lists -/

/-- The exponent `x ^ α s ^ r`. -/
noncomputable def jetExp (K : ℕ) (α : List ℕ) (r : ℕ) : Option (Fin K) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun b => b.elim r fun k => α.getD k 0

theorem jetLin_jetPoly (f : (Option (Fin K) →₀ ℕ) → ℂ) (R : ZPoly) (r : ℕ) :
    jetLin f (jetC (jetPoly K R) * jetS ^ r) =
      (R.map fun t => (t.2 : ℂ) * f (jetExp K t.1 r)).sum := by
  induction R with
  | nil => simp [jetPoly, jetPolyR]
  | cons t R ih =>
    have h : jetPoly K (t :: R) =
        C (t.2 : ℂ) * ∏ k : Fin K, X k ^ t.1.getD k 0 + jetPoly K R := by
      simp [jetPoly, jetPolyR]
    have hm : jetC (C (t.2 : ℂ) * ∏ k : Fin K, X k ^ t.1.getD k 0) * jetS ^ r =
        monomial (jetExp K t.1 r) (t.2 : ℂ) := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_option]
      simp only [jetExp, Finsupp.equivFunOnFinite_symm_apply_apply, Option.elim_none,
        Option.elim_some, jetC, map_mul, rename_C, map_prod, map_pow, rename_X]
      ring
    rw [h, jetC, map_add, add_mul, map_add, hm, jetLin_monomial, ih, List.map_cons,
      List.sum_cons]

/-- `n (n + 1) ⋯ (n + k - 1)`, computed. -/
def pochN (n k : ℕ) : ℕ := ((List.range k).map fun j => n + j).prod

theorem poch_natCast (n k : ℕ) : poch n k = pochN n k := by
  unfold poch pochN
  rw [Finset.prod_range fun j => ((n : ℂ) + j), ← List.prod_ofFn, Nat.cast_list_prod,
    List.map_map]
  congr 1
  apply List.ext_getElem <;> simp

/-- The terms of `jetVal` at a label `n` whose only negative power is `-r` at `a`: coefficient,
degree and label of the face family. -/
def jetTermList (K : ℕ) (g : List ℕ) (P : ZPoly) (n : List ℤ) (a r : ℕ) :
    List (ℤ × ℕ × List ℤ) :=
  (((jetPowZ (ZPoly.diff a P) r).filter fun t =>
    (List.range K).all fun b => g.contains b || t.1.getD b 0 == 0).map fun t =>
      (t.2 * (((g.map fun i => pochN (n.getD i 0).toNat (t.1.getD i 0)).prod : ℕ) : ℤ),
        ((List.range K).map fun b => t.1.getD b 0).sum,
        g.map fun i => max (n.getD i 0) 0 + (t.1.getD i 0 : ℤ))).filter fun e => e.1 != 0

theorem sum_filter_ne (L : List (ℤ × ℕ × List ℤ)) (h : ℕ × List ℤ → ℂ) :
    ((L.filter fun e => e.1 != 0).map fun e => (e.1 : ℂ) * h e.2).sum =
      (L.map fun e => (e.1 : ℂ) * h e.2).sum := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    by_cases h0 : e.1 = 0
    · rw [List.filter_cons, ite_eq_right (by simp [h0]), ih, List.map_cons, List.sum_cons, h0]
      simp
    · rw [List.filter_cons, ite_eq_left (by simp [h0]), List.map_cons, List.sum_cons, ih,
        List.map_cons, List.sum_cons]

namespace JetFamily

variable (A : JetFamily N K)

/-- The value of a term. -/
noncomputable def termVal (s d : ℂ) (r : ℕ) (e : ℕ × List ℤ) : ℂ :=
  poch (A.F.Lp * d / 2 - s) (A.F.Lp * r - (e.1 + r)) * A.F.val (toVec N e.2) (d + 2 * r)

/-- **The value at a label with one negative power** as an explicit sum. -/
theorem jetVal_eq_list {P : ZPoly} (hP : A.P = jetPoly K P) (n : List ℤ) (a : Fin K) (r : ℕ)
    (hr : r = 0 ∨ ZPoly.isZeroB (ZPoly.diff a (ZPoly.diff a P)) = true)
    (hn : ∀ b : Fin K, negPart (toVec K n) b = (Pi.single a r : Fin K → ℕ) b) (d : ℂ) :
    A.jetVal (toVec K n) d =
      ((jetTermList K (List.ofFn fun i => (A.g i : ℕ)) P n a r).map fun e =>
        (e.1 : ℂ) * A.termVal (∑ b, (toVec K n b : ℂ)) d r e.2).sum := by
  classical
  have hn' : negPart (toVec K n) = Pi.single a r := funext hn
  have hs : ∑ b, (Pi.single a r : Fin K → ℕ) b = r := by simp
  have hpow : jetPow A.P (Pi.single a r) 1 =
      jetC (jetPoly K (jetPowZ (ZPoly.diff a P) r)) * jetS ^ r := by
    rcases hr with rfl | hr
    · simp [jetPowZ, jetPoly, jetPolyR]
    · rw [jetPow_single_one (by rw [hP, pderiv_jetPoly, pderiv_jetPoly, jetPoly_eq_zero hr]),
        jetPoly_powZ, hP, pderiv_jetPoly]
  rw [jetVal, hn', hs, hpow, jetLin_jetPoly, jetTermList, sum_filter_ne]
  rw [← list_sum_map_mul_left, List.map_map]
  induction jetPowZ (ZPoly.diff a P) r with
  | nil => rfl
  | cons t R ih =>
    have hon : ((List.range K).all fun b =>
        (List.ofFn fun i => (A.g i : ℕ)).contains b || t.1.getD b 0 == 0) = true ↔
          A.OnFace (jetExp K t.1 r) := by
      simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, List.contains_iff_mem,
        List.mem_ofFn, beq_iff_eq, OnFace, Set.mem_range]
      refine ⟨fun h i hi => (h i i.isLt).resolve_left fun ⟨j, hj⟩ => hi ⟨j, Fin.ext hj⟩,
        fun h b hb => ?_⟩
      by_cases h' : ∃ i, (A.g i : ℕ) = b
      · exact Or.inl h'
      · exact Or.inr (h ⟨b, hb⟩ fun ⟨i, hi⟩ => h' ⟨i, congrArg Fin.val hi⟩)
    rw [List.map_cons, List.sum_cons, ih, List.filter_cons]
    by_cases h : A.OnFace (jetExp K t.1 r)
    · rw [ite_eq_left h, ite_eq_left (hon.2 h), List.map_cons, List.sum_cons]
      congr 1
      have h1 : ∑ b, jetExp K t.1 r (some b) = ((List.range K).map fun b => t.1.getD b 0).sum :=
        (sum_map_range fun b => t.1.getD b 0).symm
      have h2 : jetExp K t.1 r none = r := rfl
      have h3 : ∏ i, poch (A.posFace (toVec K n) i : ℂ) (A.faceExp (jetExp K t.1 r) i) =
          ((((List.ofFn fun i => (A.g i : ℕ)).map fun i =>
            pochN (n.getD i 0).toNat (t.1.getD i 0)).prod : ℕ) : ℂ) := by
        rw [List.map_ofFn, List.prod_ofFn, Nat.cast_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Function.comp_apply, ← poch_natCast]
        congr 1
        have : A.posFace (toVec K n) i = ((n.getD (A.g i) 0).toNat : ℤ) := by
          simp only [posFace, toVec]
          omega
        rw [this, Int.cast_natCast]
      have h4 : A.posFace (toVec K n) + LineFamily.natZ (A.faceExp (jetExp K t.1 r)) =
          toVec N ((List.ofFn fun i => (A.g i : ℕ)).map fun i =>
            max (n.getD i 0) 0 + (t.1.getD i 0 : ℤ)) := by
        funext i
        simp only [toVec, List.map_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
          i.isLt, dite_true, Option.getD_some, Function.comp_apply]
        rfl
      rw [h1, h2, h3, h4, Function.comp_apply, termVal]
      have h5 : (-1 : ℂ) ^ r * (-1) ^ r = 1 := by rw [← mul_pow]; simp
      generalize ((List.ofFn fun i => (A.g i : ℕ)).map fun i =>
        pochN (n.getD i 0).toNat (t.1.getD i 0)).prod = q
      generalize A.F.val _ _ = v
      push_cast
      linear_combination ((t.2 : ℂ) * poch (A.F.Lp * d / 2 - ∑ b, (toVec K n b : ℂ))
        (A.F.Lp * r - (((List.range K).map fun b => t.1.getD b 0).sum + r)) * q * v) * h5
    · rw [ite_eq_right h, ite_eq_right (mt hon.1 h)]
      ring

/-- The checks of a relabelling symmetry between the labels `n`, `n'` with one negative power `-r`
at `a`, `a'`: `τ` relabels the variables of the face. -/
def symOk (N K : ℕ) (g : List ℕ) (P : ZPoly) (G : NPoly) (n n' : List ℤ) (a a' : Fin K) (r : ℕ)
    (τ : List ℕ) (B : List (ℕ × List ℤ)) : Bool :=
  decide (∀ b : Fin K, negPart (toVec K n) b = (Pi.single a r : Fin K → ℕ) b) &&
  decide (∀ b : Fin K, negPart (toVec K n') b = (Pi.single a' r : Fin K → ℕ) b) &&
  decide (∑ b, toVec K n b = ∑ b, toVec K n' b) &&
  (decide (r = 0) || (ZPoly.isZeroB (ZPoly.diff a (ZPoly.diff a P)) &&
    ZPoly.isZeroB (ZPoly.diff a' (ZPoly.diff a' P)))) &&
  ((jetTermList K g P n a r).all fun e => faceRelabelOk N G G τ e.2.2 B) &&
  decide (((jetTermList K g P n a r).map fun e => (e.1, e.2.1, permLabel τ e.2.2)).Perm
    (jetTermList K g P n' a' r))

/-- **A checked relabelling is a symmetry of the values.** -/
theorem jetVal_eq_of_check {P : ZPoly} (hP : A.P = jetPoly K P) {G : NPoly} (hG : A.F.S.G = G)
    {g : List ℕ} (hg : (List.ofFn fun i => (A.g i : ℕ)) = g)
    {n n' : List ℤ} {a a' : Fin K} {r : ℕ} {τ : List ℕ} {B : List (ℕ × List ℤ)}
    (h : symOk N K g P G n n' a a' r τ B = true) {d : ℂ} (hd : Irr d) :
    A.jetVal (toVec K n') d = A.jetVal (toVec K n) d := by
  subst hg
  simp only [symOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have hs : ∑ b, (toVec K n b : ℂ) = ∑ b, (toVec K n' b : ℂ) := by exact_mod_cast h3
  rw [A.jetVal_eq_list hP n a r (h4.imp id And.left) h1,
    A.jetVal_eq_list hP n' a' r (h4.imp id And.right) h2, ← hs, ← (h6.map _).sum_eq, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  simp only [Function.comp_apply, termVal]
  rw [A.F.val_permLabel_of_faceCheck A.F rfl G G hG hG τ e.2.2 B (List.all_eq_true.1 h5 e he)
    (irr_add_two_mul hd r)]

end JetFamily

end QED.DimReg.F3cJet
