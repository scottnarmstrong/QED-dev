/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Relation
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Tactic.LinearCombination

/-!
# Products of linear forms as sorted lists

A list of pairs `(e, c)` stands for a polynomial in `t` and in the operators which lower a power.
The key `e` has digits of 4 bits: the digit `0` is the power of `t`, and the digit `b + 1` says how
often the power of number `b` is lowered. So the product with one of the operators or with `t` adds
a constant to the key, and it keeps the order of the keys.

* `mergeL`, `mulF`: the sum of two lists, and the product with a linear form. For sorted lists
  equal keys are collected and the coefficient `0` is left out. The results do not depend on that;
* `expn fs w`: the product of the forms `fs`, where the digit `a` of `w` is the power of the form
  of number `a`; `expn_eval`: **the list is the product of the forms**;
* `collect T`: one element for each lowering, with the positive and the negative part of the
  polynomial in `t` at `t = T`; `collect_eq` and `collect_sum` say that the parts are values of
  polynomials which do not depend on `T`.
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.LineCone

namespace QED.DimReg.GaussCert

/-! ### Lists -/

/-- A term in front of a list, if its coefficient is not `0`. -/
def consL (e : ℕ) (c : ℤ) (l : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  bif isZ c then l else (e, c) :: l

/-- The inner recursion of `mergeL`. -/
def mergeAux (a : ℕ × ℤ) (p : List (ℕ × ℤ)) (f : List (ℕ × ℤ) → List (ℕ × ℤ)) :
    List (ℕ × ℤ) → List (ℕ × ℤ)
  | [] => a :: p
  | b :: q => bif Nat.blt a.1 b.1 then a :: f (b :: q) else
      bif Nat.blt b.1 a.1 then b :: mergeAux a p f q else consL a.1 (a.2 + b.2) (f q)

/-- The sum of two sorted lists. -/
def mergeL : List (ℕ × ℤ) → List (ℕ × ℤ) → List (ℕ × ℤ)
  | [] => fun q => q
  | a :: p => mergeAux a p (mergeL p)

/-- The product of a list with one term. -/
def shiftL (δ : ℕ) (x : ℤ) (p : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  p.map fun u => (u.1 + δ, u.2 * x)

/-- The product of a list with the form `f`. -/
def mulF (f p : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  f.foldr (fun u l => mergeL (shiftL u.1 u.2 p) l) []

/-- The product with the power `n` of a form. -/
def powL (f : List (ℕ × ℤ)) (p : List (ℕ × ℤ)) : ℕ → List (ℕ × ℤ)
  | 0 => p
  | n + 1 => mulF f (powL f p n)

/-- **The product of the forms** with the powers in the digits of `w`. -/
def expn : List (List (ℕ × ℤ)) → ℕ → List (ℕ × ℤ)
  | [], _ => [(0, 1)]
  | f :: fs, w => powL f (expn fs (w / 16)) (w % 16)

/-- The sum of the first `n` digits. -/
def digSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, w => w % 16 + digSum n (w / 16)

/-! ### The polynomial of a list -/

section Eval

variable {K : ℕ} {t : ℝ}

/-- The monomial of a key. -/
noncomputable def keyMon (K : ℕ) (t : ℝ) (e : ℕ) : MvPolynomial (Fin K) ℝ :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun b : Fin K => dgt e (b + 1))
    (t ^ dgt e 0)

/-- The polynomial of a list. -/
noncomputable def evalL (K : ℕ) (t : ℝ) (l : List (ℕ × ℤ)) : MvPolynomial (Fin K) ℝ :=
  (l.map fun u => MvPolynomial.C (u.2 : ℝ) * keyMon K t u.1).sum

@[simp] theorem evalL_nil : evalL K t [] = 0 := rfl

theorem evalL_cons (u : ℕ × ℤ) (l : List (ℕ × ℤ)) :
    evalL K t (u :: l) = MvPolynomial.C (u.2 : ℝ) * keyMon K t u.1 + evalL K t l := by
  simp [evalL]

theorem evalL_consL (e : ℕ) (c : ℤ) (l : List (ℕ × ℤ)) :
    evalL K t (consL e c l) = MvPolynomial.C (c : ℝ) * keyMon K t e + evalL K t l := by
  rw [consL]
  cases h : isZ c with
  | true =>
    rw [isZ_eq, decide_eq_true_eq] at h
    simp [h]
  | false => rw [Bool.cond_false, evalL_cons]

theorem not_lt_of_blt {a b : ℕ} (h : Nat.blt a b = false) : ¬ a < b := by
  rw [← Nat.blt_eq, h]
  exact Bool.false_ne_true

theorem evalL_mergeAux (a : ℕ × ℤ) (p : List (ℕ × ℤ)) (f : List (ℕ × ℤ) → List (ℕ × ℤ))
    (hf : ∀ q, evalL K t (f q) = evalL K t p + evalL K t q) : ∀ q : List (ℕ × ℤ),
      evalL K t (mergeAux a p f q) = evalL K t (a :: p) + evalL K t q
  | [] => by simp [mergeAux]
  | b :: q => by
    rw [mergeAux]
    cases h1 : Nat.blt a.1 b.1 with
    | true => rw [Bool.cond_true, evalL_cons, hf, evalL_cons a p, add_assoc]
    | false =>
      rw [Bool.cond_false]
      cases h2 : Nat.blt b.1 a.1 with
      | true =>
        rw [Bool.cond_true, evalL_cons, evalL_mergeAux a p f hf q, evalL_cons b q]
        ring
      | false =>
        have h3 : a.1 = b.1 :=
          le_antisymm (not_lt.1 (not_lt_of_blt h2)) (not_lt.1 (not_lt_of_blt h1))
        rw [Bool.cond_false, evalL_consL, hf, evalL_cons, evalL_cons, h3]
        push_cast
        rw [map_add]
        ring

theorem evalL_mergeL : ∀ p q : List (ℕ × ℤ),
    evalL K t (mergeL p q) = evalL K t p + evalL K t q
  | [], q => by simp [mergeL]
  | a :: p, q => evalL_mergeAux a p (mergeL p) (evalL_mergeL p) q

/-- The keys have `K + 1` digits, and these are at most `r`. -/
def KeysLe (K r : ℕ) (l : List (ℕ × ℤ)) : Prop :=
  ∀ u ∈ l, (∀ a ≤ K, dgt u.1 a ≤ r) ∧ u.1 < 16 ^ (K + 1)

theorem mem_mergeAux {a : ℕ × ℤ} {p : List (ℕ × ℤ)} {f : List (ℕ × ℤ) → List (ℕ × ℤ)}
    {Q : ℕ → Prop} (ha : Q a.1) (hp : ∀ u ∈ p, Q u.1)
    (hf : ∀ q : List (ℕ × ℤ), (∀ u ∈ q, Q u.1) → ∀ u ∈ f q, Q u.1) :
    ∀ q : List (ℕ × ℤ), (∀ u ∈ q, Q u.1) → ∀ u ∈ mergeAux a p f q, Q u.1
  | [], _ => by
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ha
    · exact hp u hu
  | b :: q, hq => by
    have hb := hq b List.mem_cons_self
    have hq' : ∀ u ∈ q, Q u.1 := fun u hu => hq u (List.mem_cons_of_mem _ hu)
    intro u hu
    rw [mergeAux] at hu
    cases h1 : Nat.blt a.1 b.1 with
    | true =>
      rw [h1, Bool.cond_true] at hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact ha
      · exact hf _ hq u hu
    | false =>
      rw [h1, Bool.cond_false] at hu
      cases h2 : Nat.blt b.1 a.1 with
      | true =>
        rw [h2, Bool.cond_true] at hu
        rcases List.mem_cons.1 hu with rfl | hu
        · exact hb
        · exact mem_mergeAux ha hp hf q hq' u hu
      | false =>
        rw [h2, Bool.cond_false, consL] at hu
        cases h3 : isZ (a.2 + b.2) with
        | true =>
          rw [h3, Bool.cond_true] at hu
          exact hf _ hq' u hu
        | false =>
          rw [h3, Bool.cond_false] at hu
          rcases List.mem_cons.1 hu with rfl | hu
          · exact ha
          · exact hf _ hq' u hu

theorem mem_mergeL {Q : ℕ → Prop} : ∀ p q : List (ℕ × ℤ), (∀ u ∈ p, Q u.1) → (∀ u ∈ q, Q u.1) →
    ∀ u ∈ mergeL p q, Q u.1
  | [], _, _, hq => hq
  | a :: p, q, hp, hq => mem_mergeAux (hp a List.mem_cons_self)
      (fun u hu => hp u (List.mem_cons_of_mem _ hu))
      (fun q hq => mem_mergeL p q (fun u hu => hp u (List.mem_cons_of_mem _ hu)) hq) q hq

/-! ### Linear forms -/

/-- The factor of a digit of a key: `t` or an operator. -/
noncomputable def digVar (K : ℕ) (t : ℝ) (i : ℕ) : MvPolynomial (Fin K) ℝ :=
  if i = 0 then MvPolynomial.C t else if h : i - 1 < K then MvPolynomial.X ⟨i - 1, h⟩ else 0

theorem keyMon_zero : keyMon K t 0 = 1 := by
  have h : (Finsupp.equivFunOnFinite.symm fun b : Fin K => dgt 0 (b + 1)) = 0 := by
    ext b
    simp [dgt]
  rw [keyMon, h]
  simp [dgt]

theorem keyMon_add {e i : ℕ} (h : dgt e i ≤ 14) (hi : i ≤ K) :
    keyMon K t (e + 16 ^ i) = keyMon K t e * digVar K t i := by
  rcases i with _ | i
  · have h1 : (fun b : Fin K => dgt (e + 16 ^ 0) (b + 1)) = fun b : Fin K => dgt e (b + 1) := by
      funext b
      rw [dgt_add h]
      simp
    rw [keyMon, h1, dgt_add h, digVar, ite_eq_left rfl, ite_eq_left rfl, pow_succ, keyMon,
      mul_comm (MvPolynomial.monomial _ _), MvPolynomial.C_mul_monomial, mul_comm t]
  · have h1 : (Finsupp.equivFunOnFinite.symm fun b : Fin K => dgt (e + 16 ^ (i + 1)) (b + 1)) =
        (Finsupp.equivFunOnFinite.symm fun b : Fin K => dgt e (b + 1)) +
          Finsupp.single ⟨i, hi⟩ 1 := by
      ext b
      simp [dgt_add h, Finsupp.single_apply, Fin.ext_iff, eq_comm]
    have h2 : dgt (e + 16 ^ (i + 1)) 0 = dgt e 0 := by simp [dgt_add h]
    rw [keyMon, h1, h2, digVar, ite_eq_right i.succ_ne_zero, dite_eq_left (by simpa using hi),
      MvPolynomial.X, keyMon, MvPolynomial.monomial_mul_monomial, mul_one]
    rfl

/-- Raising a digit that is at most `14` gives no carry. -/
theorem add_pow_lt {M e i : ℕ} (h : dgt e i ≤ 14) (hi : i < M) (he : e < 16 ^ M) :
    e + 16 ^ i < 16 ^ M := by
  induction M generalizing e i with
  | zero => exact absurd hi i.not_lt_zero
  | succ M ih =>
    rw [pow_succ'] at he ⊢
    rcases i with _ | i
    · rw [dgt_zero] at h
      rw [pow_zero]
      omega
    · rw [dgt_succ] at h
      have := ih (e := e / 16) h (by omega) (by omega)
      rw [pow_succ']
      omega

/-- **A list that is a linear form**: the keys are `0` or the unit of one digit. -/
def IsForm (K : ℕ) (f : List (ℕ × ℤ)) : Prop := ∀ u ∈ f, u.1 = 0 ∨ ∃ i ≤ K, u.1 = 16 ^ i

theorem evalL_shiftL {δ : ℕ} (x : ℤ) (hδ : δ = 0 ∨ ∃ i ≤ K, δ = 16 ^ i) {r : ℕ} (hr : r ≤ 14) :
    ∀ p : List (ℕ × ℤ), KeysLe K r p →
      evalL K t (shiftL δ x p) = MvPolynomial.C (x : ℝ) * keyMon K t δ * evalL K t p ∧
        KeysLe K (r + 1) (shiftL δ x p)
  | [], _ => ⟨by simp [shiftL], fun u hu => by simp [shiftL] at hu⟩
  | u :: p, h => by
    obtain ⟨h1, h2⟩ := evalL_shiftL x hδ hr p fun v hv => h v (List.mem_cons_of_mem _ hv)
    have h3 := h u List.mem_cons_self
    have h4 : keyMon K t (u.1 + δ) = keyMon K t u.1 * keyMon K t δ := by
      rcases hδ with rfl | ⟨i, hi, rfl⟩
      · rw [add_zero, keyMon_zero, mul_one]
      · have h5 : keyMon K t (16 ^ i) = digVar K t i := by
          have := keyMon_add (K := K) (t := t) (e := 0) (i := i) (by simp [dgt]) hi
          rwa [zero_add, keyMon_zero, one_mul] at this
        rw [keyMon_add ((h3.1 i hi).trans hr) hi, h5]
    refine ⟨?_, fun v hv => ?_⟩
    · have h5 : shiftL δ x (u :: p) = (u.1 + δ, u.2 * x) :: shiftL δ x p := rfl
      rw [h5, evalL_cons, h1, h4, evalL_cons]
      push_cast
      rw [map_mul]
      ring
    · rcases List.mem_cons.1 hv with rfl | hv
      · refine ⟨fun a ha => ?_, ?_⟩
        · rcases hδ with rfl | ⟨i, hi, rfl⟩
          · exact (h3.1 a ha).trans (Nat.le_succ r)
          · change dgt (u.1 + 16 ^ i) a ≤ _
            rw [dgt_add ((h3.1 i hi).trans hr)]
            have := h3.1 a ha
            split_ifs <;> omega
        · rcases hδ with rfl | ⟨i, hi, rfl⟩
          · exact h3.2
          · exact add_pow_lt ((h3.1 i hi).trans hr) (Nat.lt_succ_of_le hi) h3.2
      · exact h2 v hv

theorem evalL_mulF {f p : List (ℕ × ℤ)} (hf : IsForm K f) {r : ℕ} (hr : r ≤ 14)
    (hp : KeysLe K r p) : evalL K t (mulF f p) = evalL K t f * evalL K t p ∧
      KeysLe K (r + 1) (mulF f p) := by
  induction f with
  | nil => exact ⟨by simp [mulF], fun u hu => by simp [mulF] at hu⟩
  | cons u f ih =>
    obtain ⟨h1, h2⟩ := ih fun v hv => hf v (List.mem_cons_of_mem _ hv)
    obtain ⟨h3, h4⟩ := evalL_shiftL (t := t) u.2 (hf u List.mem_cons_self) hr p hp
    have h5 : mulF (u :: f) p = mergeL (shiftL u.1 u.2 p) (mulF f p) := rfl
    rw [h5]
    refine ⟨?_, fun v => mem_mergeL (Q :=
        fun e => (∀ a ≤ K, dgt e a ≤ r + 1) ∧ e < 16 ^ (K + 1)) _ _ h4 h2 v⟩
    rw [evalL_mergeL, h1, h3, evalL_cons]
    ring

theorem evalL_powL {f p : List (ℕ × ℤ)} (hf : IsForm K f) {r : ℕ} (hp : KeysLe K r p) :
    ∀ n, r + n ≤ 15 → evalL K t (powL f p n) = evalL K t f ^ n * evalL K t p ∧
      KeysLe K (r + n) (powL f p n)
  | 0, _ => ⟨by simp [powL], hp⟩
  | n + 1, h => by
    obtain ⟨h1, h2⟩ := evalL_powL hf hp n (by omega)
    obtain ⟨h3, h4⟩ := evalL_mulF (t := t) hf (by omega) h2
    refine ⟨?_, h4⟩
    rw [powL, h3, h1]
    ring

/-- **The list `expn fs w` is the product of the forms** with the powers in the digits of `w`. The
digits of its keys are at most the sum of the powers. -/
theorem expn_eval : ∀ (fs : List (List (ℕ × ℤ))) (w : ℕ),
    (∀ a < fs.length, dgt w a ≠ 0 → IsForm K (fs.getD a [])) → digSum fs.length w ≤ 15 →
      evalL K t (expn fs w) =
        ∏ a ∈ Finset.range fs.length, evalL K t (fs.getD a []) ^ dgt w a ∧
      KeysLe K (digSum fs.length w) (expn fs w)
  | [], w, _, _ => by
    refine ⟨?_, fun u hu => ?_⟩
    · simp [expn, evalL, keyMon_zero]
    · rw [expn, List.mem_singleton] at hu
      subst hu
      exact ⟨fun a _ => by simp [dgt], by positivity⟩
  | f :: fs, w, hf, hw => by
    have hw' : w % 16 + digSum fs.length (w / 16) ≤ 15 := hw
    obtain ⟨h1, h2⟩ := expn_eval fs (w / 16) (fun a ha h => by
      have := hf (a + 1) (by simpa using ha) (by rwa [dgt_succ])
      rwa [List.getD_cons_succ] at this) (by omega)
    rw [List.length_cons, Finset.prod_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, dgt_succ, dgt_zero]
    rw [expn, ← h1, digSum]
    by_cases h0 : w % 16 = 0
    · rw [h0]
      exact ⟨by simp [powL], by simpa [powL] using h2⟩
    · have h3 : IsForm K f := by
        have := hf 0 (by simp) (by rwa [dgt_zero])
        rwa [List.getD_cons_zero] at this
      obtain ⟨h4, h5⟩ := evalL_powL (t := t) h3 h2 (w % 16) (by omega)
      exact ⟨by rw [h4, mul_comm], by rwa [add_comm (w % 16)]⟩

end Eval

/-! ### One element for each lowering -/

/-- Puts the term `c T ^ j` of the lowering `e` in front of a collected list. -/
def putC (T e j : ℕ) (c : ℤ) : List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | [] => [(e, c.toNat * T ^ j, (-c).toNat * T ^ j)]
  | u :: l => bif Nat.beq u.1 e then
      (e, u.2.1 + c.toNat * T ^ j, u.2.2 + (-c).toNat * T ^ j) :: l
    else (e, c.toNat * T ^ j, (-c).toNat * T ^ j) :: u :: l

/-- **The list with one element for each lowering**, if the list is sorted: the lowering, and the
positive and the negative part of the polynomial in `t` at `t = T`. -/
def collect (T : ℕ) (l : List (ℕ × ℤ)) : List (ℕ × ℕ × ℕ) :=
  l.foldr (fun u l => putC T (u.1 / 16) (u.1 % 16) u.2 l) []

open Polynomial in
/-- The function `putC` for polynomials. -/
noncomputable def putP (e j : ℕ) (c : ℤ) : List (ℕ × ℕ[X] × ℕ[X]) → List (ℕ × ℕ[X] × ℕ[X])
  | [] => [(e, (c.toNat : ℕ[X]) * X ^ j, ((-c).toNat : ℕ[X]) * X ^ j)]
  | u :: l => bif Nat.beq u.1 e then
      (e, u.2.1 + (c.toNat : ℕ[X]) * X ^ j, u.2.2 + ((-c).toNat : ℕ[X]) * X ^ j) :: l
    else (e, (c.toNat : ℕ[X]) * X ^ j, ((-c).toNat : ℕ[X]) * X ^ j) :: u :: l

open Polynomial in
/-- The collected list with polynomials. -/
noncomputable def collectP (l : List (ℕ × ℤ)) : List (ℕ × ℕ[X] × ℕ[X]) :=
  l.foldr (fun u l => putP (u.1 / 16) (u.1 % 16) u.2 l) []

/-- **The numbers in `collect T` are the values at `T`** of polynomials that do not depend on
`T`. -/
theorem collect_eq (T : ℕ) (l : List (ℕ × ℤ)) :
    collect T l = (collectP l).map fun u => (u.1, u.2.1.eval T, u.2.2.eval T) := by
  have h (e j : ℕ) (c : ℤ) (l : List (ℕ × Polynomial ℕ × Polynomial ℕ)) :
      putC T e j c (l.map fun u => (u.1, u.2.1.eval T, u.2.2.eval T)) =
        (putP e j c l).map fun u => (u.1, u.2.1.eval T, u.2.2.eval T) := by
    cases l with
    | nil => simp [putC, putP]
    | cons u l =>
      rw [List.map_cons, putC, putP]
      cases h1 : Nat.beq u.1 e <;> simp
  induction l with
  | nil => rfl
  | cons u l ih =>
    change putC T _ _ _ (collect T l) = List.map _ (putP _ _ _ (collectP l))
    rw [ih, h]

/-- **The polynomials give the sum of the list**, for each `t` in a commutative ring. -/
theorem collect_sum {R : Type*} [CommRing R] (t : R) (I : ℕ → R) (l : List (ℕ × ℤ)) :
    ((collectP l).map fun u => (u.2.1.eval₂ (Nat.castRingHom R) t -
      u.2.2.eval₂ (Nat.castRingHom R) t) * I u.1).sum =
        (l.map fun u => (u.2 : R) * t ^ (u.1 % 16) * I (u.1 / 16)).sum := by
  have h (e j : ℕ) (c : ℤ) (l : List (ℕ × Polynomial ℕ × Polynomial ℕ)) :
      ((putP e j c l).map fun u => (u.2.1.eval₂ (Nat.castRingHom R) t -
        u.2.2.eval₂ (Nat.castRingHom R) t) * I u.1).sum = (c : R) * t ^ j * I e +
          (l.map fun u => (u.2.1.eval₂ (Nat.castRingHom R) t -
            u.2.2.eval₂ (Nat.castRingHom R) t) * I u.1).sum := by
    have hc : (c : R) = (c.toNat : R) - ((-c).toNat : R) := by
      have := congrArg (Int.cast (R := R)) (Int.toNat_sub_toNat_neg c)
      rw [← this]
      push_cast
      rfl
    cases l with
    | nil => simp [putP, hc]; ring
    | cons u l =>
      rw [putP]
      cases h1 : Nat.beq u.1 e with
      | true =>
        rw [Bool.cond_true, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
          Nat.eq_of_beq_eq_true h1, hc]
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_natCast,
          Polynomial.eval₂_X_pow]
        ring
      | false =>
        rw [Bool.cond_false, List.map_cons, List.sum_cons, hc]
        simp only [Polynomial.eval₂_mul, Polynomial.eval₂_natCast, Polynomial.eval₂_X_pow]
        ring
  induction l with
  | nil => rfl
  | cons u l ih =>
    change (List.map _ (putP _ _ _ (collectP l))).sum = _
    rw [h, ih, List.map_cons, List.sum_cons]

end QED.DimReg.GaussCert

end
