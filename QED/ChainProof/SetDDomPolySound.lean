/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDDomPoly
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Soundness of the packed polynomial arithmetic

Packed polynomials denote elements of `ℤ[s₁₁, …, d₀]`. Addition is always sound. Multiplication
and the derivations are sound on polynomials whose digits pass `domValid`.
-/

public section

open MvPolynomial
open QED.Algebra.IBPCert (intIsZero eq_zero_of_intIsZero)

namespace QED.ChainProof.SetDModel

/-- The monomial with the given packed exponents. -/
@[expose] noncomputable def domMono (m : ℕ) : MvPolynomial (Fin 11) ℤ :=
  ∏ k : Fin 11, X k ^ domDigit k m

/-- The polynomial denoted by a packed list. -/
@[expose] noncomputable def domToPoly (p : DomPoly) : MvPolynomial (Fin 11) ℤ :=
  (p.map fun s => C s.2 * domMono s.1).sum

@[simp] theorem domToPoly_nil : domToPoly [] = 0 := rfl

@[simp] theorem domToPoly_cons (s : ℕ × ℤ) (p : DomPoly) :
    domToPoly (s :: p) = C s.2 * domMono s.1 + domToPoly p := by simp [domToPoly]

@[simp] theorem domToPoly_append (p q : DomPoly) :
    domToPoly (p ++ q) = domToPoly p + domToPoly q := by simp [domToPoly]

theorem domToPoly_merge : ∀ (n : ℕ) (p q : DomPoly),
    domToPoly (domMerge n p q) = domToPoly p + domToPoly q
  | 0, p, q => by simp [domMerge]
  | _ + 1, [], q => by simp [domMerge]
  | _ + 1, a :: p, [] => by simp [domMerge]
  | n + 1, a :: p, b :: q => by
    have hadd : ∀ x y : ℤ, Int.add x y = x + y := fun _ _ => rfl
    rw [domMerge]
    cases h1 : Nat.blt a.1 b.1
    · cases h2 : Nat.beq a.1 b.1
      · simp only [Bool.cond_false, domToPoly_cons, domToPoly_merge n]
        ring
      · have he := Nat.eq_of_beq_eq_true h2
        cases h3 : intIsZero (Int.add a.2 b.2)
        · simp only [Bool.cond_false, Bool.cond_true, domToPoly_cons, domToPoly_merge n, hadd,
            he, C_add]
          ring
        · have hz := eq_zero_of_intIsZero h3
          rw [hadd] at hz
          have hz' : (C a.2 + C b.2 : MvPolynomial (Fin 11) ℤ) = 0 := by rw [← C_add, hz, C_0]
          simp only [Bool.cond_false, Bool.cond_true, domToPoly_cons, domToPoly_merge n, he]
          linear_combination (-domMono b.1) * hz'
    · simp only [Bool.cond_true, domToPoly_cons, domToPoly_merge n]
      ring

theorem domToPoly_add (p q : DomPoly) : domToPoly (domAdd p q) = domToPoly p + domToPoly q :=
  domToPoly_merge _ p q

private theorem pairs_sum : ∀ l : List DomPoly,
    ((domPairs l).map domToPoly).sum = (l.map domToPoly).sum
  | [] => rfl
  | [_] => rfl
  | p :: q :: l => by simp [domPairs, domToPoly_add, pairs_sum l, add_assoc]

theorem domToPoly_sum : ∀ (n : ℕ) (l : List DomPoly),
    domToPoly (domSum n l) = (l.map domToPoly).sum
  | 0, l => by
    rw [domSum]
    induction l with
    | nil => rfl
    | cons p l ih => simp [domToPoly_add, ih]
  | _ + 1, [] => rfl
  | _ + 1, [p] => by simp [domSum]
  | n + 1, p :: q :: l => by rw [domSum, domToPoly_sum n, pairs_sum]

/-! ### Digits -/

private theorem mask_testBit : ∀ k < 11,
    (18595508138820112 : ℕ).testBit (5 * k + 4) = true := by decide

theorem domDigit_lt {m k : ℕ} (h : domSmall m = true) (hk : k < 11) :
    m / 32 ^ k % 32 < 16 := by
  have h0 : m &&& 18595508138820112 = 0 := Nat.eq_of_beq_eq_true h
  have h1 := congrArg (fun n => n.testBit (5 * k + 4)) h0
  simp only [Nat.testBit_and, mask_testBit k hk, Bool.and_true, Nat.zero_testBit] at h1
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at h1
  rw [pow_add, pow_mul, ← Nat.div_div_eq_div_mul] at h1
  norm_num at h1
  omega

private theorem div_add {m n : ℕ} (hm : domSmall m = true) (hn : domSmall n = true) :
    ∀ k ≤ 11, (m + n) / 32 ^ k = m / 32 ^ k + n / 32 ^ k
  | 0, _ => by simp
  | k + 1, hk => by
    have h1 := domDigit_lt hm (show k < 11 by omega)
    have h2 := domDigit_lt hn (show k < 11 by omega)
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      div_add hm hn k (by omega)]
    omega

theorem domDigit_eq (k m : ℕ) : domDigit k m = m / 32 ^ k % 32 := rfl

theorem domDigit_add {m n k : ℕ} (hm : domSmall m = true) (hn : domSmall n = true)
    (hk : k < 11) : domDigit k (m + n) = domDigit k m + domDigit k n := by
  have h1 := domDigit_lt hm hk
  have h2 := domDigit_lt hn hk
  rw [domDigit_eq, domDigit_eq, domDigit_eq, div_add hm hn k hk.le]
  omega

theorem domMono_add {m n : ℕ} (hm : domSmall m = true) (hn : domSmall n = true) :
    domMono (m + n) = domMono m * domMono n := by
  simp only [domMono, ← Finset.prod_mul_distrib, ← pow_add]
  exact Finset.prod_congr rfl fun k _ => by rw [domDigit_add hm hn k.2]

theorem domToPoly_shift {t : ℕ × ℤ} (ht : domSmall t.1 = true) :
    ∀ {p : DomPoly}, domValid p = true →
      domToPoly (domShift t p) = C t.2 * domMono t.1 * domToPoly p
  | [], _ => by simp [domShift]
  | s :: p, h => by
    simp only [domValid, List.all_cons, Bool.and_eq_true] at h
    have ih := domToPoly_shift ht (p := p) h.2
    have hs : domMono (Nat.add s.1 t.1) = domMono s.1 * domMono t.1 := domMono_add h.1 ht
    have hc : (C (Int.mul s.2 t.2) : MvPolynomial (Fin 11) ℤ) = C s.2 * C t.2 := C_mul
    rw [domShift, List.map_cons, domToPoly_cons, ← domShift, ih, hs, hc, domToPoly_cons]
    ring

theorem domToPoly_mul {m p : DomPoly} (hm : domValid m = true) (hp : domValid p = true) :
    domToPoly (domMul m p) = domToPoly m * domToPoly p := by
  rw [domMul, domToPoly_sum]
  induction m with
  | nil => simp
  | cons t m ih =>
    simp only [domValid, List.all_cons, Bool.and_eq_true] at hm
    simp only [List.map_cons, List.sum_cons, domToPoly_shift hm.1 hp, ih hm.2, domToPoly_cons]
    ring

theorem domVar_small : ∀ k < 11, domSmall (domVar k) = true := by decide +kernel

theorem domDigit_var : ∀ k < 11, ∀ j < 11, domDigit j (domVar k) = if j = k then 1 else 0 := by
  decide +kernel

theorem domMono_var (k : Fin 11) : domMono (domVar k) = X k := by
  rw [domMono, Finset.prod_eq_single k]
  · rw [domDigit_var k k.2 k k.2, ite_eq_left rfl, pow_one]
  · intro j _ hj
    rw [domDigit_var k k.2 j j.2, ite_eq_right (fun h => hj (Fin.ext h)), pow_zero]
  · simp

end QED.ChainProof.SetDModel
