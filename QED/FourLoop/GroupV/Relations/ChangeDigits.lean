/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.PackedChanges
public import Mathlib.Data.Int.ModEq

/-!
# Change Digits

Radix encodings of signed coefficients and extraction of packed natural-number digits.
-/

@[expose] public section

open Finset
namespace QED.FourLoop.GroupV.Relations.ChangeProof

/-- The function `andB` is true if and only if both arguments are true. -/
theorem andB_true (a b : Bool) : andB a b = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

/-- Masking the lowest bits gives the remainder modulo the corresponding power of two. -/
theorem land_mod (x n : ℕ) : Nat.land x (2 ^ n - 1) = x % 2 ^ n :=
  Nat.and_two_pow_sub_one_eq_mod x n

/-- The lowest `n` bits of `x` are congruent to `x` modulo `2 ^ n`. -/
theorem low_eq (x n : ℕ) :
    (↑(Nat.land x (2 ^ n - 1)) : ℤ) ≡ (x : ℤ) [ZMOD 2 ^ n] := by
  rw [land_mod, Int.natCast_mod, Int.natCast_pow]
  exact Int.mod_modEq _ _

/-- The unsigned representative is congruent to the original signed integer. -/
theorem toM_spec (z : ℤ) : (toM z : ℤ) ≡ z [ZMOD 2 ^ 800] := by
  unfold toM
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
  exact Int.mod_modEq _ _

/-- A positional sum with signed coefficients. -/
def encode (B : ℤ) {n : ℕ} (f : Fin n → ℤ) : ℤ :=
  ∑ i, f i * B ^ i.val

private theorem encode_succ (B : ℤ) {n : ℕ} (f : Fin (n + 1) → ℤ) :
    encode B f = f 0 + B * encode B (fun i => f i.succ) := by
  rw [encode, Fin.sum_univ_succ, encode, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem encode_sub (B : ℤ) {n : ℕ} (f g : Fin n → ℤ) :
    encode B (fun i => f i - g i) = encode B f - encode B g := by
  simp only [encode, sub_mul, Finset.sum_sub_distrib]

/-- The positional sum with signed coefficients is additive. -/
theorem encode_add (B : ℤ) {n : ℕ} (f g : Fin n → ℤ) :
    encode B (fun i => f i + g i) = encode B f + encode B g := by
  simp only [encode, add_mul, Finset.sum_add_distrib]

/-- A common factor of all coefficients can be taken out of the positional sum. -/
theorem encode_smul (B z : ℤ) {n : ℕ} (f : Fin n → ℤ) :
    encode B (fun i => z * f i) = z * encode B f := by
  simp only [encode, Finset.mul_sum, mul_assoc]

/-- The positional sum of a single coefficient `z` at place `j` is `z * B ^ j`. -/
theorem encode_single (B : ℤ) {n : ℕ} (j : Fin n) (z : ℤ) :
    encode B (fun i => if i = j then z else 0) = z * B ^ j.val := by
  classical
  simp [encode, ite_mul]

/-- If each coefficient is strictly between the two signed limits of one
radix lane, vanishing modulo the full word forces every coefficient to vanish. -/
theorem encode_zero {B : ℤ} (hB : 0 < B) {n : ℕ} (f : Fin n → ℤ)
    (hf : ∀ i, |f i| < B)
    (h : encode B f ≡ 0 [ZMOD B ^ n]) : ∀ i, f i = 0 := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    rw [encode_succ, pow_succ'] at h
    have h₀ := h.of_dvd (dvd_mul_right B (B ^ n))
    rw [Int.add_modulus_mul_modEq_iff] at h₀
    have hd := Int.modEq_zero_iff_dvd.mp h₀
    have hzero : f 0 = 0 := by
      by_contra hn
      exact (not_le_of_gt (hf 0)) (Int.le_abs_of_dvd hn hd)
    rw [hzero, zero_add, ← mul_zero B] at h
    refine Fin.cases hzero (ih _ (fun i => hf i.succ) ?_)
    exact Int.ModEq.mul_left_cancel' hB.ne' h

/-- Equal encodings recover equal coefficients when their differences fit in one digit. -/
theorem encode_inj {B : ℤ} (hB : 0 < B) {n : ℕ} (f g : Fin n → ℤ)
    (hf : ∀ i, |f i - g i| < B)
    (h : encode B f ≡ encode B g [ZMOD B ^ n]) : f = g := by
  have hz : encode B (fun i => f i - g i) ≡ 0 [ZMOD B ^ n] := by
    rw [encode_sub]
    simpa only [sub_self] using h.sub (Int.ModEq.refl (encode B g))
  funext i
  exact sub_eq_zero.mp (encode_zero hB _ hf hz i)

/-- An unsigned positional sum. -/
def pack (B : ℕ) {n : ℕ} (f : Fin n → ℕ) : ℕ :=
  ∑ i, f i * B ^ i.val

/-- The unsigned positional sum is the first digit plus `B` times the sum of the other digits. -/
theorem pack_succ (B : ℕ) {n : ℕ} (f : Fin (n + 1) → ℕ) :
    pack B f = f 0 + B * pack B (fun i => f i.succ) := by
  rw [pack, Fin.sum_univ_succ, pack, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A positional sum of `n` digits below `B` is below `B ^ n`. -/
theorem pack_lt {B : ℕ} (_hB : 0 < B) {n : ℕ} (f : Fin n → ℕ) (hf : ∀ i, f i < B) :
    pack B f < B ^ n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack_succ, pow_succ']
    have h₁ := Nat.mul_le_mul_left B (ih _ (fun i => hf i.succ))
    rw [Nat.mul_succ] at h₁
    have h₀ := hf 0
    omega

/-- Division and remainder recover a bounded digit from an unsigned positional sum. -/
theorem pack_digit {B : ℕ} (hB : 0 < B) {n : ℕ}
    (f : Fin n → ℕ) (hf : ∀ i, f i < B) (j : Fin n) :
    pack B f / B ^ j.val % B = f j := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) j <;> rw [pack_succ]
    · simp [Nat.mod_eq_of_lt (hf 0)]
    · have hd : (f 0 + B * pack B (fun i => f i.succ)) / B =
          pack B (fun i => f i.succ) := by
        rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hf 0), zero_add]
      rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, hd]
      exact ih _ (fun i => hf i.succ) j

/-- Dividing by `B ^ n` removes a positional sum of `n` digits below `B` and leaves the higher
part `m`. -/
theorem pack_shift {B : ℕ} {n : ℕ} (hB : 0 < B) (f : Fin n → ℕ)
    (hf : ∀ i, f i < B) (m : ℕ) :
    (pack B f + B ^ n * m) / B ^ n = m := by
  rw [Nat.add_mul_div_left _ _ (pow_pos hB _), Nat.div_eq_of_lt (pack_lt hB f hf), zero_add]

/-- Shifting right and masking recover a bounded digit in a power-of-two base. -/
theorem pack_digit_shift {B : ℕ} {n : ℕ} (hB : 0 < B) (f : Fin n → ℕ)
    (hf : ∀ i, f i < B) (m : ℕ) (j : Fin n) :
    (pack B f + B ^ n * m) / B ^ j.val % B = f j := by
  have hn : n = j.val + 1 + (n - (j.val + 1)) := by have := j.isLt; omega
  have hpow : B ^ n * m = B ^ (j.val + 1) * (B ^ (n - (j.val + 1)) * m) := by
    conv_lhs => rw [hn]
    rw [pow_add, mul_assoc]
  rw [hpow, pow_succ, mul_assoc, Nat.add_mul_div_left _ _ (pow_pos hB _),
    Nat.add_mul_mod_self_left, pack_digit hB f hf]

/-- A sum of positional sums over a list is the positional sum of the digitwise sums. -/
theorem pack_sum {α : Type*} (B : ℕ) {n : ℕ} (l : List α) (f : α → Fin n → ℕ) :
    (l.map fun a => pack B (f a)).sum = pack B (fun i => (l.map fun a => f a i).sum) := by
  induction l with
  | nil => simp [pack]
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.map_cons, List.sum_cons, pack, add_mul, Finset.sum_add_distrib]

private theorem pack_single (B : ℕ) {n : ℕ} (j : Fin n) (z : ℕ) :
    pack B (fun i => if i = j then z else 0) = z * B ^ j.val := by
  classical
  simp [pack, ite_mul]

/-- A sum over `List.range n` is the sum over `Fin n`. -/
theorem sum_range_eq_fin {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  rw [Fin.sum_univ_eq_sum_range f n]
  rfl

end QED.FourLoop.GroupV.Relations.ChangeProof
