/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEGaussRun
public import QED.ThreeLoopE.SetEGaussGrade
public import QED.Algebra.IBPCertSectorSound
import QED.ChainProof.SetDDomPolySound
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Truncated expansions for the Gaussian mean: correctness of the lists

The value of a packed polynomial, digit by digit, and the correctness of the operations on lists of
`SetEGaussRun.lean` and of the Horner scheme `eRun`. This file is independent of the family.
-/

public section

namespace QED.ThreeLoopE.SetEGauss

open MvPolynomial QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector QED.ChainProof.SetDModel

/-- Polynomials in the nine letters, `d` and the variable which records the weight. -/
abbrev ERing := MvPolynomial (Fin 11) ℤ

/-- The monomial with the given packed exponents. -/
@[expose] noncomputable def eMono (m : ℕ) : ERing := ∏ k : Fin 11, X k ^ domDigit k m

/-- The value of a packed polynomial. -/
@[expose] noncomputable def eVal (p : DomPoly) : ERing := Ent.eval eMono p

@[simp] theorem eVal_nil : eVal [] = 0 := rfl

@[simp] theorem eVal_cons (s : ℕ × ℤ) (p : DomPoly) :
    eVal (s :: p) = (s.2 : ERing) * eMono s.1 + eVal p := Ent.eval_cons _ _ _

theorem eVal_addE (p q : DomPoly) : eVal (addE p q) = eVal p + eVal q := Ent.eval_addE _ _ _

theorem eVal_tree (k : ℕ) (l : List DomPoly) : eVal (tree k l) = (l.map eVal).sum :=
  Ent.eval_tree _ _ _

/-! ### Digits -/

theorem domDigit_zero (n : ℕ) : domDigit 0 n = n % 32 := by simp [domDigit_eq]

theorem domDigit_succ (k n : ℕ) : domDigit (k + 1) n = domDigit k (n / 32) := by
  rw [domDigit_eq, domDigit_eq, pow_succ', Nat.div_div_eq_div_mul]

theorem domVar_succ (v : ℕ) : domVar (v + 1) = 32 * domVar v := pow_succ' 32 v

/-- Lowering a nonzero digit changes no other digit. -/
theorem domDigit_sub : ∀ (v m : ℕ), domDigit v m ≠ 0 → ∀ k,
    domDigit k m = domDigit k (m - domVar v) + if k = v then 1 else 0
  | 0, m, h, 0 => by
    rw [domDigit_zero] at h ⊢; rw [domDigit_zero, show domVar 0 = 1 from rfl]; simp; omega
  | 0, m, h, k + 1 => by
    rw [domDigit_zero] at h
    rw [domDigit_succ, domDigit_succ, show domVar 0 = 1 from rfl,
      show (m - 1) / 32 = m / 32 by omega]
    simp
  | v + 1, m, h, 0 => by
    have h1 : 32 * domVar v ≤ m := by
      rw [← domVar_succ]; by_contra h2
      exact h (by rw [domDigit_eq, Nat.div_eq_of_lt (show m < 32 ^ (v + 1) from not_le.1 h2)])
    rw [domDigit_zero, domDigit_zero, domVar_succ]; simp; omega
  | v + 1, m, h, k + 1 => by
    rw [domDigit_succ] at h
    rw [domDigit_succ, domDigit_succ, domVar_succ,
      show (m - 32 * domVar v) / 32 = m / 32 - domVar v by omega, domDigit_sub v _ h k]
    simp

theorem eMono_sub {v m : ℕ} (hv : v < 11) (h : domDigit v m ≠ 0) :
    eMono m = X ⟨v, hv⟩ * eMono (m - domVar v) := by
  have h1 : ∀ k : Fin 11, (X k : ERing) ^ domDigit k m =
      X k ^ (if k = ⟨v, hv⟩ then 1 else 0) * X k ^ domDigit k (m - domVar v) := fun k => by
    rw [domDigit_sub v m h k, pow_add, mul_comm]; simp only [Fin.ext_iff]
  rw [eMono, Finset.prod_congr rfl fun k _ => h1 k, Finset.prod_mul_distrib, eMono]
  congr 1
  rw [Finset.prod_eq_single ⟨v, hv⟩ (fun k _ hk => by rw [ite_eq_right hk, pow_zero])
    (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, pow_one]

theorem eMono_add {m n : ℕ} (hm : domSmall m = true) (hn : domSmall n = true) :
    eMono (m + n) = eMono m * eMono n := domMono_add hm hn

theorem eMono_zero : eMono 0 = 1 := by
  refine Finset.prod_eq_one fun k _ => ?_
  rw [domDigit_eq, Nat.zero_div, Nat.zero_mod, pow_zero]

/-- The exponents of a packed monomial. -/
@[expose] noncomputable def eExp (m : ℕ) : Fin 11 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k => domDigit k m

@[simp] theorem eExp_apply (m : ℕ) (k : Fin 11) : eExp m k = domDigit k m := rfl

theorem eMono_eq (m : ℕ) : eMono m = monomial (eExp m) 1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, C_1, one_mul]; rfl

theorem pderiv_eMono (y : Fin 11) (m : ℕ) :
    pderiv y (eMono m) = (domDigit y m : ERing) * eMono (m - domVar y) := by
  rw [eMono_eq, eMono_eq, pderiv_monomial, eExp_apply, one_mul]
  by_cases h : domDigit y m = 0
  · rw [h]; simp
  · have he : eExp m - Finsupp.single y 1 = eExp (m - domVar y) := by
      ext k
      rw [Finsupp.tsub_apply, eExp_apply, eExp_apply, domDigit_sub y m h k, Finsupp.single_apply]
      simp only [Fin.ext_iff, eq_comm (a := (y : ℕ))]
      split_ifs <;> simp
    rw [he, ← map_natCast (C : ℤ →+* ERing), C_mul_monomial, mul_one]

private theorem mask_bit : ∀ i < 55, (18595508138820112 : ℕ).testBit i = true →
    i % 5 = 4 := by decide

theorem domSmall_of_digit {m : ℕ} (h : ∀ k < 11, domDigit k m < 16) : domSmall m = true := by
  have h0 : m &&& 18595508138820112 = 0 := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i < 55
    · cases h1 : (18595508138820112 : ℕ).testBit i
      · rw [Bool.and_false]
      · have h2 := h (i / 5) (by omega)
        have h3 : i = 5 * (i / 5) + 4 := by have := mask_bit i hi h1; omega
        rw [Bool.and_true, h3, Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not, pow_add,
          pow_mul, ← Nat.div_div_eq_div_mul]
        rw [domDigit_eq] at h2
        norm_num
        omega
    · rw [Nat.testBit_lt_two_pow (i := i) (x := 18595508138820112)
        (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (n := 2) (by norm_num)
          (not_lt.1 hi))), Bool.and_false]
  have h1 : Nat.land m 18595508138820112 = 0 := h0
  rw [domSmall, h1]; rfl

/-- A monomial stays small when a nonzero exponent is lowered. -/
theorem domSmall_sub {v m : ℕ} (hm : domSmall m = true) (h : domDigit v m ≠ 0) :
    domSmall (m - domVar v) = true := domSmall_of_digit fun k hk => by
  have h1 := domDigit_lt hm hk
  have h2 := domDigit_sub v m h k
  rw [domDigit_eq k m] at h2
  omega

/-! ### Lists of terms -/

/-- The kept part of a term, up to an element of `S`. -/
theorem eShift_val {keep : ℕ → Bool} {S : AddSubgroup ERing}
    (hS : ∀ m (c : ℤ), keep m = false → (c : ERing) * eMono m ∈ S) {k : ℕ} {c : ℤ}
    (hk : domSmall k = true) : ∀ {l : DomPoly}, (∀ t ∈ l, domSmall t.1 = true) →
      (c : ERing) * eMono k * eVal l - eVal (eShift keep k c l) ∈ S
  | [], _ => by simp [eShift]
  | t :: l, h => by
    have ih := eShift_val hS (c := c) hk (l := l) fun u hu => h u (List.mem_cons_of_mem _ hu)
    have hm : eMono (Nat.add t.1 k) = eMono t.1 * eMono k := eMono_add (h t List.mem_cons_self) hk
    have hc : ((Int.mul t.2 c : ℤ) : ERing) = t.2 * c := Int.cast_mul _ _
    have he : eShift keep k c (t :: l) = bif keep (Nat.add t.1 k) then
      (Nat.add t.1 k, Int.mul t.2 c) :: eShift keep k c l else eShift keep k c l := rfl
    rw [he, eVal_cons]
    cases h1 : keep (Nat.add t.1 k)
    · have h2 := S.add_mem ih (hS _ (Int.mul t.2 c) h1)
      rw [hm, hc] at h2
      rw [Bool.cond_false]
      convert h2 using 1; ring
    · rw [Bool.cond_true, eVal_cons, hm, hc]
      convert ih using 1; ring

theorem eLow_val {keep : ℕ → Bool} {S : AddSubgroup ERing}
    (hS : ∀ m (c : ℤ), keep m = false → (c : ERing) * eMono m ∈ S) {y k : ℕ} (hy : y < 11) {c : ℤ}
    (hk : domSmall k = true) : ∀ {l : DomPoly}, (∀ t ∈ l, domSmall t.1 = true) →
      (c : ERing) * eMono k * pderiv ⟨y, hy⟩ (eVal l) - eVal (eLow keep y k c l) ∈ S
  | [], _ => by simp [eLow]
  | t :: l, h => by
    have hs := h t List.mem_cons_self
    have ih := eLow_val hS hy (c := c) hk (l := l) fun u hu => h u (List.mem_cons_of_mem _ hu)
    have he : eLow keep y k c (t :: l) = bif Nat.beq (domDigit y t.1) 0 then eLow keep y k c l else
      bif keep (Nat.add (Nat.sub t.1 (domVar y)) k) then
        (Nat.add (Nat.sub t.1 (domVar y)) k,
          Int.mul t.2 (Int.mul c (Int.ofNat (domDigit y t.1)))) :: eLow keep y k c l
      else eLow keep y k c l := rfl
    have hd := pderiv_eMono ⟨y, hy⟩ t.1
    have hi : pderiv (⟨y, hy⟩ : Fin 11) ((t.2 : ERing)) = 0 := Derivation.map_intCast _ _
    rw [he, eVal_cons, map_add, Derivation.leibniz, hd, hi, smul_zero, add_zero, smul_eq_mul]
    cases h0 : Nat.beq (domDigit y t.1) 0
    · have h0' : domDigit y t.1 ≠ 0 := Nat.ne_of_beq_eq_false h0
      have hs' : domSmall (t.1 - domVar y) = true := domSmall_sub hs h0'
      have hm : eMono (Nat.add (Nat.sub t.1 (domVar y)) k) = eMono (t.1 - domVar y) * eMono k :=
        eMono_add hs' hk
      have hc : ((Int.mul t.2 (Int.mul c (Int.ofNat (domDigit y t.1))) : ℤ) : ERing) =
          t.2 * (c * (domDigit y t.1 : ERing)) := by
        change ((t.2 * (c * ((domDigit y t.1 : ℕ) : ℤ)) : ℤ) : ERing) = _
        push_cast; rfl
      cases h1 : keep (Nat.add (Nat.sub t.1 (domVar y)) k)
      · have h2 := S.add_mem ih (hS _ (Int.mul t.2 (Int.mul c (Int.ofNat (domDigit y t.1)))) h1)
        rw [hm, hc] at h2
        simp only [Bool.cond_false]
        convert h2 using 1; ring
      · simp only [Bool.cond_false, Bool.cond_true, eVal_cons, hm, hc]
        convert ih using 1; ring
    · rw [Nat.eq_of_beq_eq_true h0]
      simp only [Bool.cond_true, Nat.cast_zero, zero_mul, mul_zero, zero_add]
      exact ih

theorem eSmall_spec : ∀ {l : DomPoly}, eSmall l = true → ∀ t ∈ l, domSmall t.1 = true
  | [], _ => by simp
  | u :: l, h => by
    have he : eSmall (u :: l) = bif domSmall u.1 then eSmall l else false := rfl
    rw [he] at h
    cases hu : domSmall u.1
    · rw [hu] at h; cases h
    · rw [hu] at h
      intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      exacts [hu, eSmall_spec h t ht]

/-- The value of a polynomial in the letters with packed coefficients. -/
@[expose] noncomputable def eMVal (M : EMat) : ERing := (M.map fun t => eMono t.1 * eVal t.2).sum

@[simp] theorem eMVal_nil : eMVal [] = 0 := rfl

@[simp] theorem eMVal_cons (t : ℕ × DomPoly) (M : EMat) :
    eMVal (t :: M) = eMono t.1 * eVal t.2 + eMVal M := by simp [eMVal]

theorem eMVal_split {v : ℕ} (hv : v < 11) : ∀ M : EMat,
    eMVal M = eMVal (eRest v M) + X ⟨v, hv⟩ * eMVal (ePeel v M)
  | [] => by simp [eRest, ePeel]
  | t :: M => by
    have ih := eMVal_split hv M
    have h1 : eRest v (t :: M) = bif Nat.beq (domDigit v t.1) 0 then t :: eRest v M
      else eRest v M := rfl
    have h2 : ePeel v (t :: M) = bif Nat.beq (domDigit v t.1) 0 then ePeel v M else
      (Nat.sub t.1 (domVar v), t.2) :: ePeel v M := rfl
    rw [h1, h2, eMVal_cons, ih]
    cases h : Nat.beq (domDigit v t.1) 0
    · have h0 : domDigit v t.1 ≠ 0 := Nat.ne_of_beq_eq_false h
      simp only [Bool.cond_false, eMVal_cons]
      rw [eMono_sub hv h0]
      change _ = _ + X ⟨v, hv⟩ * (eMono (t.1 - domVar v) * _ + _)
      ring
    · simp only [Bool.cond_true, eMVal_cons]; ring

theorem eRest_mem {v : ℕ} : ∀ {M : EMat} {t : ℕ × DomPoly}, t ∈ eRest v M → t ∈ M
  | [], _, h => h
  | u :: M, t, h => by
    have h1 : eRest v (u :: M) = bif Nat.beq (domDigit v u.1) 0 then u :: eRest v M
      else eRest v M := rfl
    rw [h1] at h
    cases h2 : Nat.beq (domDigit v u.1) 0 <;> rw [h2] at h
    · exact List.mem_cons_of_mem _ (eRest_mem h)
    · rcases List.mem_cons.1 h with rfl | h
      exacts [List.mem_cons_self, List.mem_cons_of_mem _ (eRest_mem h)]

theorem ePeel_mem {v : ℕ} : ∀ {M : EMat} {t : ℕ × DomPoly}, t ∈ ePeel v M → ∃ u ∈ M, u.2 = t.2
  | [], _, h => by cases h
  | u :: M, t, h => by
    have h1 : ePeel v (u :: M) = bif Nat.beq (domDigit v u.1) 0 then ePeel v M else
      (Nat.sub u.1 (domVar v), u.2) :: ePeel v M := rfl
    rw [h1] at h
    cases h2 : Nat.beq (domDigit v u.1) 0 <;> rw [h2] at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨u, List.mem_cons_self, rfl⟩
      · obtain ⟨w, hw, h⟩ := ePeel_mem h; exact ⟨w, List.mem_cons_of_mem _ hw, h⟩
    · obtain ⟨w, hw, h⟩ := ePeel_mem h; exact ⟨w, List.mem_cons_of_mem _ hw, h⟩

theorem eDone_val : ∀ {M : EMat}, eDone M = true → eMVal M = (M.map fun t => eVal t.2).sum
  | [], _ => rfl
  | t :: M, h => by
    have h1 : eDone (t :: M) = bif Nat.beq t.1 0 then eDone M else false := rfl
    rw [h1] at h
    cases h2 : Nat.beq t.1 0 <;> rw [h2] at h
    · cases h
    · rw [eMVal_cons, Nat.eq_of_beq_eq_true h2, eMono_zero, one_mul, eDone_val h]; simp

/-! ### The Horner scheme -/

/-- **Correctness of the Horner scheme.** `Ev` is the evaluation of a polynomial in the letters, in
which the letter `v` acts by `A v`; the result represents it up to an element of `S rem`. -/
theorem eRun_sound {V : Type*} [AddCommGroup V] {val Ev : ERing →+ V} {S : ℕ → AddSubgroup V}
    {A : ℕ → V →+ V} {act : ℕ → ℕ → DomPoly → DomPoly} {ok : ℕ → DomPoly → Bool}
    {keep : ℕ → ℕ → Bool} {good : DomPoly → Prop}
    (hgood : ∀ c, good c → Ev (eVal c) = val (eVal c) ∧ ∀ t ∈ c, domSmall t.1 = true)
    (hkeep : ∀ rem m (c : ℤ), keep rem m = false → val ((c : ERing) * eMono m) ∈ S rem) :
    ∀ (n : ℕ) (vs : List (ℕ × ℕ)) (rem : ℕ) (M : EMat) (R : DomPoly),
    (∀ p ∈ vs, ∀ rem b, ok p.1 b = true →
      A p.1 (val (eVal b)) - val (eVal (act rem p.1 b)) ∈ S rem) →
    (∀ p ∈ vs, ∀ rem, ∀ y ∈ S (rem + p.2), A p.1 y ∈ S rem) →
    (∀ p ∈ vs, ∃ h : p.1 < 11, ∀ P, Ev (X ⟨p.1, h⟩ * P) = A p.1 (Ev P)) →
    (∀ t ∈ M, good t.2) → eRun act ok keep n vs rem M = some R →
      Ev (eMVal M) - val (eVal R) ∈ S rem
  | 0, _, _, _, _, _, _, _, _, h => by simp [eRun] at h
  | n + 1, vs, rem, [], R, _, _, _, _, h => by
    simp only [eRun, List.isEmpty_nil, Bool.cond_true, Option.some.injEq] at h
    subst h; simp
  | n + 1, [], rem, t :: M, R, _, _, _, hM, h => by
    simp only [eRun, List.isEmpty_cons, Bool.cond_false] at h
    cases h1 : eDone (t :: M) <;> rw [h1] at h
    · simp at h
    · simp only [Bool.cond_true, Option.some.injEq] at h
      rw [← h, eVal_tree, eDone_val h1, List.map_map]
      generalize t :: M = M at hM
      induction M with
      | nil => simp
      | cons t M ih =>
        obtain ⟨he, hs⟩ := hgood _ (hM t List.mem_cons_self)
        have h2 := (S rem).add_mem (eShift_val (S := (S rem).comap val) (c := 1) (hkeep rem)
          (show domSmall 0 = true from rfl) hs) (ih fun u hu => hM u (List.mem_cons_of_mem _ hu))
        simp only [List.map_cons, List.sum_cons, map_add, he, Function.comp_apply]
        rw [Int.cast_one, one_mul, eMono_zero, one_mul, map_sub] at h2
        convert h2 using 1; abel
  | n + 1, (v, r) :: vs, rem, t :: M, R, ha, hA, hX, hM, h => by
    simp only [eRun, List.isEmpty_cons, Bool.cond_false] at h
    generalize hM' : t :: M = M' at h hM
    obtain ⟨hv, hX'⟩ := hX _ List.mem_cons_self
    split at h
    · cases h
    · rename_i a h1
      split at h
      · cases h
      · rename_i b h2
        cases h3 : ok v b <;> rw [h3] at h
        · simp at h
        · simp only [Bool.cond_true, Option.some.injEq] at h
          have i1 := eRun_sound hgood hkeep n vs rem _ a
            (fun p hp => ha p (List.mem_cons_of_mem _ hp))
            (fun p hp => hA p (List.mem_cons_of_mem _ hp))
            (fun p hp => hX p (List.mem_cons_of_mem _ hp)) (fun t ht => hM t (eRest_mem ht)) h1
          have i2 := eRun_sound hgood hkeep n _ (rem + r) _ b ha hA hX
            (fun t ht => by obtain ⟨u, hu, h⟩ := ePeel_mem ht; rw [← h]; exact hM u hu) h2
          have i3 := hA _ List.mem_cons_self rem _ i2
          have i4 := ha _ List.mem_cons_self rem b h3
          rw [← h, eVal_addE, eMVal_split hv M', map_add, map_add, hX']
          rw [map_sub] at i3
          convert (S rem).add_mem i1 ((S rem).add_mem i3 i4) using 1; abel

end QED.ThreeLoopE.SetEGauss
