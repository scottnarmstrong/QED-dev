/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.IBPCertPoly
public import QED.Polylog.Basic
public import QED.Polylog.LiN
public import QED.Polylog.Zeta5
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime

/-!
# Reflective HPL integrals: coefficients

Kernel-friendly arithmetic for the evaluator of `QED.Polylog.HPLCert`: rational numbers whose
denominator is positive by construction, and rational combinations of monomials in the constants
`log 2`, `π²`, `ζ(3)`, `ζ(5)`, `Li₄(1/2)`, `Li₅(1/2)`. A monomial is stored as a natural number, the
product of the primes `2, 3, 5, 7, 11, 13` standing for these constants, so that monomials are
multiplied by `Nat.mul` and compared by `Nat.blt`.

## Main definitions

* `QED.Polylog.HPL.HplCertQ`: a rational `num / (den + 1)`.
* `QED.Polylog.HPL.hplCertMerge`: the sum of two sorted sparse lists.
* `QED.Polylog.HPL.hplCertMono`: the value of a monomial.
* `QED.Polylog.HPL.HplCertK`: rational combinations of monomials, with value `HplCertK.val`.
-/

@[expose] public section

open Real QED.Algebra.IBPCert

namespace QED.Polylog.HPL

/-! ### Rational numbers -/

/-- The rational number `num / (den + 1)`. -/
structure HplCertQ where
  /-- The numerator. -/
  num : ℤ
  /-- The predecessor of the denominator. -/
  den : ℕ

namespace HplCertQ

/-- The value of a rational number. -/
noncomputable def val (q : HplCertQ) : ℝ := (q.num : ℝ) / ((q.den : ℝ) + 1)

/-- The rational `n / m`, for `m ≠ 0`, with common factors removed. -/
def norm (n : ℤ) (m : ℕ) : HplCertQ :=
  let g := Nat.gcd n.natAbs m
  match n with
  | .ofNat a => ⟨.ofNat (a / g), m / g - 1⟩
  | .negSucc a => ⟨Int.negOfNat ((a + 1) / g), m / g - 1⟩

theorem val_norm (n : ℤ) {m : ℕ} (hm : 0 < m) : (norm n m).val = (n : ℝ) / (m : ℝ) := by
  have key : ∀ a : ℕ, ((a / Nat.gcd a m : ℕ) : ℝ) / (((m / Nat.gcd a m - 1 : ℕ) : ℝ) + 1) =
      (a : ℝ) / m := by
    intro a
    have hg : 0 < Nat.gcd a m := Nat.gcd_pos_of_pos_right _ hm
    have hq : 0 < m / Nat.gcd a m := Nat.div_pos (Nat.gcd_le_right _ hm) hg
    have h1 : (((m / Nat.gcd a m - 1 : ℕ) : ℝ) + 1) = ((m / Nat.gcd a m : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hq
    rw [h1, Nat.cast_div (Nat.gcd_dvd_left a m) (by exact_mod_cast hg.ne'),
      Nat.cast_div (Nat.gcd_dvd_right a m) (by exact_mod_cast hg.ne')]
    have : ((Nat.gcd a m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
    field_simp
  cases n with
  | ofNat a =>
    simp only [norm, val, Int.ofNat_eq_natCast, Int.natAbs_natCast, Int.cast_natCast]
    exact key a
  | negSucc a =>
    have h := key (a + 1)
    simp only [norm, val, Int.natAbs_negSucc, Int.negOfNat_eq, Int.cast_neg, Int.ofNat_eq_natCast,
      Int.cast_natCast, Int.cast_negSucc, neg_div, Nat.succ_eq_add_one] at h ⊢
    rw [h]

/-- An integer. -/
def ofInt (n : ℤ) : HplCertQ := ⟨n, 0⟩

@[simp] theorem val_ofInt (n : ℤ) : (ofInt n).val = n := by simp [ofInt, val]

/-- The sum. -/
def add (p q : HplCertQ) : HplCertQ :=
  bif Nat.beq p.den q.den then norm (Int.add p.num q.num) (p.den + 1)
  else norm (Int.add (Int.mul p.num (.ofNat (q.den + 1))) (Int.mul q.num (.ofNat (p.den + 1))))
    ((p.den + 1) * (q.den + 1))

theorem val_add (p q : HplCertQ) : (add p q).val = p.val + q.val := by
  have hp : (p.den : ℝ) + 1 ≠ 0 := by positivity
  have hq : (q.den : ℝ) + 1 ≠ 0 := by positivity
  unfold add
  cases h : Nat.beq p.den q.den
  · simp only [Bool.cond_false]
    rw [val_norm _ (by positivity)]
    simp only [val, Poly.int_add_eq, Poly.int_mul_eq, Int.ofNat_eq_natCast]
    push_cast
    field_simp
  · have h' := Nat.eq_of_beq_eq_true h
    simp only [Bool.cond_true]
    rw [val_norm _ (by positivity)]
    simp only [val, Poly.int_add_eq, h']
    push_cast
    ring

/-- The product. -/
def mul (p q : HplCertQ) : HplCertQ :=
  norm (Int.mul p.num q.num) ((p.den + 1) * (q.den + 1))

theorem val_mul (p q : HplCertQ) : (mul p q).val = p.val * q.val := by
  unfold mul
  rw [val_norm _ (by positivity)]
  simp only [val, Poly.int_mul_eq]
  push_cast
  rw [div_mul_div_comm]

/-- Whether the number vanishes. -/
def isZero (q : HplCertQ) : Bool := intIsZero q.num

theorem val_eq_zero {q : HplCertQ} (h : q.isZero = true) : q.val = 0 := by
  simp [val, eq_zero_of_intIsZero h]

end HplCertQ

/-! ### Sorted sparse sums -/

section Merge

variable {κ β : Type*} (cmp : κ → κ → Ordering) (add : β → β → β) (isZero : β → Bool)

/-- Merge step: insert `t` in front of the merge `rec` of the rest. -/
def hplCertMergeCons (t : κ × β) (ts : List (κ × β)) (rec : List (κ × β) → List (κ × β)) :
    List (κ × β) → List (κ × β)
  | [] => t :: ts
  | u :: us =>
    match cmp t.1 u.1 with
    | .lt => t :: rec (u :: us)
    | .gt => u :: hplCertMergeCons t ts rec us
    | .eq =>
      let p := add t.2 u.2
      bif isZero p then rec us else (t.1, p) :: rec us

/-- The sum of two sparse sums sorted by `cmp`. -/
def hplCertMerge : List (κ × β) → List (κ × β) → List (κ × β)
  | [], m => m
  | t :: ts, m => hplCertMergeCons cmp add isZero t ts (hplCertMerge ts) m

/-- The value of a sparse sum with `k ↦ b` standing for `v k b`. -/
noncomputable def hplCertSum (v : κ → β → ℝ) : List (κ × β) → ℝ
  | [] => 0
  | t :: ts => v t.1 t.2 + hplCertSum v ts

variable {cmp add isZero} {v : κ → β → ℝ}

theorem hplCertSum_append (l m : List (κ × β)) :
    hplCertSum v (l ++ m) = hplCertSum v l + hplCertSum v m := by
  induction l with
  | nil => simp [hplCertSum]
  | cons t l ih => simp [hplCertSum, ih, add_assoc]

variable (hc : ∀ k l, cmp k l = .eq → k = l) (ha : ∀ k b c, v k (add b c) = v k b + v k c)
  (hz : ∀ k b, isZero b = true → v k b = 0)

include hc ha hz

theorem hplCertSum_mergeCons (t : κ × β) (ts : List (κ × β))
    (rec : List (κ × β) → List (κ × β))
    (hrec : ∀ m, hplCertSum v (rec m) = hplCertSum v ts + hplCertSum v m) :
    ∀ m, hplCertSum v (hplCertMergeCons cmp add isZero t ts rec m) =
      hplCertSum v (t :: ts) + hplCertSum v m
  | [] => by simp [hplCertMergeCons, hplCertSum]
  | u :: us => by
    unfold hplCertMergeCons
    cases h : cmp t.1 u.1
    · simp only [hplCertSum, hrec]; ring
    · have hl := hc _ _ h
      cases h0 : isZero (add t.2 u.2)
      · simp only [h0, Bool.cond_false, hplCertSum, hrec, ha, hl]; ring
      · have h1 := hz u.1 _ h0
        rw [ha] at h1
        simp only [h0, Bool.cond_true, hplCertSum, hrec, hl]
        linear_combination -h1
    · simp only [hplCertSum, hplCertSum_mergeCons t ts rec hrec us]; ring

theorem hplCertSum_merge : ∀ l m : List (κ × β),
    hplCertSum v (hplCertMerge cmp add isZero l m) = hplCertSum v l + hplCertSum v m
  | [], m => by simp [hplCertMerge, hplCertSum]
  | t :: ts, m => hplCertSum_mergeCons hc ha hz t ts _ (hplCertSum_merge ts) m

end Merge

/-! ### Constants -/

/-- The constant standing for a prime. -/
noncomputable def hplCertGen : ℕ → ℝ
  | 2 => log 2
  | 3 => π ^ 2
  | 5 => zeta3
  | 7 => zeta5
  | 11 => Li 4 (1 / 2)
  | 13 => Li 5 (1 / 2)
  | _ => 1

/-- The monomial in the constants with Gödel number `k`; the value at `0` is `0`. -/
noncomputable def hplCertMono (k : ℕ) : ℝ :=
  if k = 0 then 0 else k.factorization.prod fun p e => hplCertGen p ^ e

theorem hplCertMono_mul (k l : ℕ) : hplCertMono (k * l) = hplCertMono k * hplCertMono l := by
  unfold hplCertMono
  by_cases hk : k = 0
  · simp [hk]
  by_cases hl : l = 0
  · simp [hl]
  simp only [hk, hl, mul_eq_zero, or_self, ↓reduceIte, Nat.factorization_mul hk hl]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _

theorem hplCertMono_prime {p : ℕ} (hp : p.Prime) : hplCertMono p = hplCertGen p := by
  simp [hplCertMono, hp.ne_zero, hp.factorization]

@[simp] theorem hplCertMono_one : hplCertMono 1 = 1 := by simp [hplCertMono]
@[simp] theorem hplCertMono_2 : hplCertMono 2 = log 2 := hplCertMono_prime (by norm_num)
@[simp] theorem hplCertMono_3 : hplCertMono 3 = π ^ 2 := hplCertMono_prime (by norm_num)
@[simp] theorem hplCertMono_5 : hplCertMono 5 = zeta3 := hplCertMono_prime (by norm_num)
@[simp] theorem hplCertMono_7 : hplCertMono 7 = zeta5 := hplCertMono_prime (by norm_num)
@[simp] theorem hplCertMono_11 : hplCertMono 11 = Li 4 (1 / 2) :=
  hplCertMono_prime (by norm_num)
@[simp] theorem hplCertMono_13 : hplCertMono 13 = Li 5 (1 / 2) :=
  hplCertMono_prime (by norm_num)
@[simp] theorem hplCertMono_4 : hplCertMono 4 = log 2 ^ 2 := by
  rw [show 4 = 2 * 2 from rfl, hplCertMono_mul, hplCertMono_2]; ring
@[simp] theorem hplCertMono_6 : hplCertMono 6 = log 2 * π ^ 2 := by
  rw [show 6 = 2 * 3 from rfl, hplCertMono_mul, hplCertMono_2, hplCertMono_3]
@[simp] theorem hplCertMono_8 : hplCertMono 8 = log 2 ^ 3 := by
  rw [show 8 = 2 * 2 * 2 from rfl, hplCertMono_mul, hplCertMono_mul, hplCertMono_2]; ring
@[simp] theorem hplCertMono_9 : hplCertMono 9 = π ^ 4 := by
  rw [show 9 = 3 * 3 from rfl, hplCertMono_mul, hplCertMono_3]; ring
@[simp] theorem hplCertMono_10 : hplCertMono 10 = log 2 * zeta3 := by
  rw [show 10 = 2 * 5 from rfl, hplCertMono_mul, hplCertMono_2, hplCertMono_5]
@[simp] theorem hplCertMono_12 : hplCertMono 12 = log 2 ^ 2 * π ^ 2 := by
  rw [show 12 = 2 * 2 * 3 from rfl, hplCertMono_mul, hplCertMono_mul, hplCertMono_2,
    hplCertMono_3]; ring
@[simp] theorem hplCertMono_15 : hplCertMono 15 = π ^ 2 * zeta3 := by
  rw [show 15 = 3 * 5 from rfl, hplCertMono_mul, hplCertMono_3, hplCertMono_5]
@[simp] theorem hplCertMono_16 : hplCertMono 16 = log 2 ^ 4 := by
  rw [show 16 = 2 * 2 * 2 * 2 from rfl, hplCertMono_mul, hplCertMono_mul, hplCertMono_mul,
    hplCertMono_2]; ring
@[simp] theorem hplCertMono_18 : hplCertMono 18 = log 2 * π ^ 4 := by
  rw [show 18 = 2 * 3 * 3 from rfl, hplCertMono_mul, hplCertMono_mul, hplCertMono_2,
    hplCertMono_3]; ring
@[simp] theorem hplCertMono_20 : hplCertMono 20 = log 2 ^ 2 * zeta3 := by
  rw [show 20 = 2 * 2 * 5 from rfl, hplCertMono_mul, hplCertMono_mul, hplCertMono_2,
    hplCertMono_5]; ring
@[simp] theorem hplCertMono_22 : hplCertMono 22 = log 2 * Li 4 (1 / 2) := by
  rw [show 22 = 2 * 11 from rfl, hplCertMono_mul, hplCertMono_2, hplCertMono_11]
@[simp] theorem hplCertMono_24 : hplCertMono 24 = log 2 ^ 3 * π ^ 2 := by
  rw [show 24 = 2 * 2 * 2 * 3 from rfl, hplCertMono_mul, hplCertMono_mul, hplCertMono_mul,
    hplCertMono_2, hplCertMono_3]; ring
@[simp] theorem hplCertMono_32 : hplCertMono 32 = log 2 ^ 5 := by
  rw [show 32 = 2 * 2 * 2 * 2 * 2 from rfl, hplCertMono_mul, hplCertMono_mul, hplCertMono_mul,
    hplCertMono_mul, hplCertMono_2]; ring

/-- A rational combination of monomials, sorted by Gödel number. -/
abbrev HplCertK := List (ℕ × HplCertQ)

namespace HplCertK

/-- The value of a combination of constants. -/
noncomputable def val (a : HplCertK) : ℝ := hplCertSum (fun k q => hplCertMono k * q.val) a

@[simp] theorem val_nil : val [] = 0 := rfl

@[simp] theorem val_cons (k : ℕ) (q : HplCertQ) (a : HplCertK) :
    val ((k, q) :: a) = hplCertMono k * q.val + val a := rfl

/-- The sum. -/
def add (a b : HplCertK) : HplCertK := hplCertMerge natCmp HplCertQ.add HplCertQ.isZero a b

theorem val_add (a b : HplCertK) : val (add a b) = val a + val b :=
  hplCertSum_merge (fun _ _ => eq_of_natCmp_eq) (fun _ _ _ => by rw [HplCertQ.val_add, mul_add])
    (fun _ _ h => by rw [HplCertQ.val_eq_zero h, mul_zero]) a b

/-- The product by a rational multiple of a monomial. -/
def mulMono (k : ℕ) (q : HplCertQ) : HplCertK → HplCertK
  | [] => []
  | t :: a => (Nat.mul k t.1, HplCertQ.mul q t.2) :: mulMono k q a

theorem val_mulMono (k : ℕ) (q : HplCertQ) :
    ∀ a : HplCertK, val (mulMono k q a) = hplCertMono k * q.val * val a
  | [] => by simp [mulMono]
  | (l, r) :: a => by
    have h : Nat.mul k l = k * l := rfl
    simp only [mulMono, val_cons, val_mulMono k q a, HplCertQ.val_mul, h, hplCertMono_mul]
    ring

/-- The product. -/
def mul : HplCertK → HplCertK → HplCertK
  | [], _ => []
  | [t], b => mulMono t.1 t.2 b
  | t :: a, b => add (mulMono t.1 t.2 b) (mul a b)

theorem val_mul : ∀ a b : HplCertK, val (mul a b) = val a * val b
  | [], b => by simp [mul]
  | [(k, q)], b => by simp [mul, val_mulMono]
  | (k, q) :: s :: a, b => by
    rw [mul, val_add, val_mulMono, val_mul (s :: a) b, val_cons k q (s :: a)]
    · ring
    · simp

/-- The product by a rational number. -/
def smul (q : HplCertQ) (a : HplCertK) : HplCertK := bif q.isZero then [] else mulMono 1 q a

theorem val_smul (q : HplCertQ) (a : HplCertK) : val (smul q a) = q.val * val a := by
  unfold smul
  cases h : q.isZero
  · simp [val_mulMono]
  · simp [HplCertQ.val_eq_zero h]

/-- Whether every coefficient vanishes. -/
def isZero (a : HplCertK) : Bool := a.all fun t => t.2.isZero

theorem val_eq_zero : ∀ {a : HplCertK}, isZero a = true → val a = 0
  | [], _ => rfl
  | (k, q) :: a, h => by
    simp only [isZero, List.all_cons, Bool.and_eq_true] at h
    rw [val_cons, HplCertQ.val_eq_zero h.1, val_eq_zero (a := a) h.2, mul_zero, zero_add]

end HplCertK

end QED.Polylog.HPL
