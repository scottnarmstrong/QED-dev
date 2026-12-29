/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.IntegralRows

/-!
# Relation Bit Packing

How to pack and extract fixed-width digits for integration-by-parts rows.
-/

@[expose] public section

open Finset
namespace QED.FourLoop.GroupV.Relations.RelationRowProof


/-- Packs a sequence of digits in fields of a given bit width. -/
def pack (w n : ℕ) (v : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range n, v i * 2 ^ (w * i)

/-- The packing depends only on the digits below `n`. -/
theorem pack_congr {w n : ℕ} {u v : ℕ → ℕ}
    (h : ∀ i < n, u i = v i) : pack w n u = pack w n v :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

/-- The packing of zeros is zero. -/
theorem pack_zero (w n : ℕ) : pack w n (fun _ => 0) = 0 := by
  simp [pack]

/-- The packing is additive in the digits. -/
theorem pack_add (w n : ℕ) (u v : ℕ → ℕ) :
    pack w n (fun i => u i + v i) = pack w n u + pack w n v := by
  simp only [pack, add_mul, sum_add_distrib]

/-- A common factor of all digits can be taken out of the packing. -/
theorem pack_mul (w n x : ℕ) (u : ℕ → ℕ) :
    pack w n (fun i => u i * x) = pack w n u * x := by
  rw [pack, pack, Finset.sum_mul]
  exact sum_congr rfl fun _ _ => by ring

/-- A packing of `n + 1` digits is the first digit plus the packing of the others shifted by one
field. -/
theorem pack_succ (w n : ℕ) (v : ℕ → ℕ) :
    pack w (n + 1) v = v 0 + pack w n (fun i => v (i + 1)) * 2 ^ w := by
  rw [pack, sum_range_succ', pack, Finset.sum_mul]
  simp only [Nat.mul_zero, pow_zero, mul_one]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun i _ => by rw [Nat.mul_succ, pow_add, mul_assoc]

/-- A packing of `n + 1` digits is the packing of the first `n` plus the last digit at its field. -/
theorem pack_last (w n : ℕ) (v : ℕ → ℕ) :
    pack w (n + 1) v = pack w n v + v n * 2 ^ (w * n) := by
  exact sum_range_succ _ _

/-- A packing of `n` digits below `2 ^ w` is below `2 ^ (w * n)`. -/
theorem pack_lt {w n : ℕ} {v : ℕ → ℕ} (hv : ∀ i < n, v i < 2 ^ w) :
    pack w n v < 2 ^ (w * n) := by
  induction n generalizing v with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack_last, Nat.mul_succ, pow_add]
    have hp := ih fun i hi => hv i (by omega)
    have hm := Nat.mul_le_mul_right (2 ^ (w * n)) (show v n + 1 ≤ 2 ^ w from hv n (by omega))
    rw [add_mul, one_mul, mul_comm (2 ^ w)] at hm
    omega

/-- Extracts a digit of a given bit width at index `i`. -/
def digit (w x i : ℕ) : ℕ := x / 2 ^ (w * i) % 2 ^ w

/-- A digit of width `w` is below `2 ^ w`. -/
theorem digit_lt (w x i : ℕ) : digit w x i < 2 ^ w :=
  Nat.mod_lt _ (by positivity)

/-- The packing of the first `n` digits of `x` is `x` modulo `2 ^ (w * n)`. -/
theorem pack_digit (w n x : ℕ) :
    pack w n (digit w x) = x % 2 ^ (w * n) := by
  induction n with
  | zero => simp [pack, Nat.mod_one]
  | succ n ih =>
    rw [pack_last, ih, Nat.mul_succ, pow_add, Nat.mod_mul, digit, Nat.mul_comm (x / _ % _)]

/-- The digit `i < n` of a packing of digits below `2 ^ w` is `v i`. -/
theorem digit_pack {w n : ℕ} {v : ℕ → ℕ} (hv : ∀ i < n, v i < 2 ^ w) {i : ℕ} (hi : i < n) :
    digit w (pack w n v) i = v i := by
  induction n generalizing v i with
  | zero => omega
  | succ n ih =>
    rw [pack_succ]
    have h0 := hv 0 (by omega)
    have hp : 0 < 2 ^ w := by positivity
    cases i with
    | zero =>
      simp [digit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h0]
    | succ i =>
      unfold digit
      rw [show w * (i + 1) = w + w * i by ring, pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt h0, zero_add]
      exact ih (fun j hj => hv (j + 1) (by omega)) (by omega)

/-- A digit of a bitwise "and" is the "and" of the digits. -/
theorem digit_and (w a b i : ℕ) :
    digit w (a &&& b) i = digit w a i &&& digit w b i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [digit, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_and]
  by_cases h : j < w <;> simp [h]

/-- The bitwise "and" of `x` with a packing is the packing of the digitwise "and". -/
theorem land_pack (w n x : ℕ) (v : ℕ → ℕ) (hv : ∀ i < n, v i < 2 ^ w) :
    x &&& pack w n v = pack w n (fun i => digit w x i &&& v i) := by
  have h := (Nat.and_le_right (n := x) (m := pack w n v)).trans_lt (pack_lt hv)
  rw [← Nat.mod_eq_of_lt h, ← pack_digit]
  exact pack_congr fun i hi => by rw [digit_and, digit_pack hv hi]

/-- The lowest `n` fields of a packing of `m >= n` digits are the packing of the first `n`
digits. -/
theorem pack_cut {w n m : ℕ} (hn : n ≤ m) (v : ℕ → ℕ)
    (hv : ∀ i < n, v i < 2 ^ w) :
    pack w m v % 2 ^ (w * n) = pack w n v := by
  induction m with
  | zero =>
    have : n = 0 := by omega
    subst n
    simp [pack]
  | succ m ih =>
    by_cases h : n ≤ m
    · have hz : v m * 2 ^ (w * m) % 2 ^ (w * n) = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow 2 (Nat.mul_le_mul_left w h)) _)
      rw [pack_last, Nat.add_mod, ih h, hz, add_zero, Nat.mod_eq_of_lt (pack_lt hv)]
    · have : n = m + 1 := by omega
      subst n
      exact Nat.mod_eq_of_lt (pack_lt hv)

/-- A packing of `n` digits is a packing of `m >= n` digits, with zeros from `n` on. -/
theorem pack_extend {w n m : ℕ} (hn : n ≤ m) (v : ℕ → ℕ) :
    pack w m (fun i => if i < n then v i else 0) = pack w n v := by
  induction m with
  | zero =>
    have : n = 0 := by omega
    subst n
    simp [pack]
  | succ m ih =>
    by_cases h : n ≤ m
    · rw [pack_last, ih h, ite_eq_right (by omega), zero_mul, add_zero]
    · have : n = m + 1 := by omega
      subst n
      exact pack_congr fun i hi => ite_eq_left hi

/-- The number `ones w n` is the packing of `n` ones. -/
theorem ones_pack {w : ℕ} (hw : 0 < w) (n : ℕ) :
    ones w n = pack w n (fun _ => 1) := by
  have hp : 1 < (2 : ℕ) ^ w := one_lt_pow₀ (by omega) (by omega)
  have h (n : ℕ) : pack w n (fun _ => 1) * (2 ^ w - 1) + 1 = 2 ^ (w * n) := by
    induction n with
    | zero => simp [pack]
    | succ n ih =>
      rw [pack_last, Nat.mul_succ, pow_add, ← ih, one_mul]
      have hp' : (2 : ℕ) ^ w - 1 + 1 = 2 ^ w := by omega
      generalize 2 ^ w - 1 = a at *
      generalize pack w n (fun _ => 1) = b at *
      generalize 2 ^ (w * n) = c at *
      rw [← hp']
      ring
  change (2 ^ (w * n) - 1) / (2 ^ w - 1) = _
  rw [← h, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]

/-- The product of `ones w n` with `x` is the packing of `n` copies of `x`. -/
theorem ones_mul_pack {w : ℕ} (hw : 0 < w) (n x : ℕ) :
    ones w n * x = pack w n (fun _ => x) := by
  rw [ones_pack hw, ← pack_mul]
  simp only [one_mul]

end QED.FourLoop.GroupV.Relations.RelationRowProof
