/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.RelationPowerBounds

/-!
# Relation Power Lanes

Identifies the masks and digit fields in the unpacked lanes of a relation row.
-/

@[expose] public section

open Finset QED.DimReg.GaussCert QED.Algebra.CompactCert
namespace QED.FourLoop.GroupV.Relations

open RelationRowProof

namespace RowProof

/-- Keeps the byte value at indices belonging to the sector. -/
def insideByte (s x i : ℕ) : ℕ := if s.testBit i then x else 0

/-- The bytes word depends only on the first 14 bytes. -/
theorem bytes_congr {a b : ℕ → ℕ} (h : ∀ i < 14, a i = b i) : bytes a = bytes b :=
  congrArg (· * 2 ^ 16) (pack_congr h)

/-- The bitwise "and" of two bytes words is the bytes word of the "and" of the bytes. -/
theorem bytes_and {a b : ℕ → ℕ}
    (ha : ∀ i < 14, a i < 256) (hb : ∀ i < 14, b i < 256) :
    bytes a &&& bytes b = bytes (fun i => a i &&& b i) := by
  unfold bytes
  rw [← zero_add (pack 8 14 a * 2 ^ 16), ← zero_add (pack 8 14 b * 2 ^ 16),
    land_lane 16 _ _ _ _ (by decide) (by decide), Nat.and_zero, zero_add, pack_and_pack ha hb]

/-- The bitwise "and" of two bytes words with higher parts is taken separately in both parts. -/
theorem lane_and {a b : ℕ → ℕ} (A B : ℕ)
    (ha : ∀ i < 14, a i < 256) (hb : ∀ i < 14, b i < 256) :
    (bytes a + A * 2 ^ 128) &&& (bytes b + B * 2 ^ 128) =
      bytes (fun i => a i &&& b i) + (A &&& B) * 2 ^ 128 := by
  rw [land_lane 128 _ _ _ _ (bytes_lt ha) (bytes_lt hb), bytes_and ha hb]

/-- The bitwise "and" of a packing with a repeated mask is the packing of each digit masked. -/
theorem land_repeated {Y n k : ℕ} {a : ℕ → ℕ} {m : ℕ} (hn : n ≤ k)
    (ha : ∀ r < n, a r < 2 ^ Y) (hm : m < 2 ^ Y) :
    pack Y n a &&& pack Y k (fun _ => m) = pack Y n (fun r => a r &&& m) := by
  rw [Nat.land_comm, land_pack _ _ _ _ ha]
  exact pack_congr fun r hr => by rw [digit_pack (fun _ _ => hm) (hr.trans_le hn), Nat.land_comm]

/-- The product of `notS s` with `0xff0000` is the bytes word with `255` outside the set `s`. -/
theorem q_eq (s : ℕ) :
    notS s * 0xff0000 = bytes (outsideByte s 255) := by
  rw [show (0xff0000 : ℕ) = 255 * 2 ^ 16 by rfl, ← mul_assoc, notS_mul, bytes]

/-- The complementary mask is the bytes word with `255` inside the set `s` plus `2 ^ 20 - 1` in
the upper part. -/
theorem p_eq (s : ℕ) :
    0xfffffffffffffffffffffffffffffffff0000 - notS s * 0xff0000 =
      bytes (insideByte s 255) + (2 ^ 20 - 1) * 2 ^ 128 := by
  apply Nat.sub_eq_of_eq_add
  have h : bytes (insideByte s 255) + bytes (outsideByte s 255) = bytes (fun _ => 255) := by
    rw [← bytes_add]
    exact bytes_congr fun i _ => by unfold insideByte outsideByte; split <;> simp
  rw [q_eq, add_right_comm, h]
  decide +kernel

/-- The family and row identifiers of a row are one number times `2 ^ 128`. -/
theorem rowHead_eq (f c r : ℕ) :
    rowHead f c r = (f + (32 * c + r) * 2 ^ 18) * 2 ^ 128 := by
  rw [rowHead, show (146 : ℕ) = 18 + 128 by rfl, pow_add]
  ring

/-- Masking a byte with `255` inside the set `s` keeps it exactly there. -/
theorem bits_inside_full (s i d : ℕ) (hd : d < 256) :
    d &&& insideByte s 255 i = insideByte s d i := by
  unfold insideByte
  split
  · exact Nat.and_two_pow_sub_one_of_lt_two_pow (show d < 2 ^ 8 from hd)
  · exact Nat.and_zero _

/-- Masking a byte with `255` outside the set `s` keeps it exactly there. -/
theorem bits_outside_full (s i d : ℕ) (hd : d < 256) :
    d &&& outsideByte s 255 i = outsideByte s d i := by
  unfold outsideByte
  split
  · exact Nat.and_zero _
  · exact Nat.and_two_pow_sub_one_of_lt_two_pow (show d < 2 ^ 8 from hd)

/-- The mask of the word of `s` with the value `7` does not change bytes at most `7` that are
inside the set `s`. -/
theorem masked_inside (s : ℕ) (a : ℕ → ℕ) (H : ℕ)
    (ha : ∀ i < 14, a i ≤ 7) :
    (bytes (fun i => insideByte s (a i) i) + H * 2 ^ 128) &&& digs s 7 =
      bytes (fun i => insideByte s (a i) i) := by
  rw [bytes_digs]
  change (bytes (fun i => insideByte s (a i) i) + H * 2 ^ 128) &&&
    bytes (insideByte s 7) = _
  have hz : bytes (insideByte s 7) + 0 * 2 ^ 128 = bytes (insideByte s 7) := by
    rw [zero_mul, add_zero]
  rw [← hz, lane_and H 0 (fun i hi => by have := ha i hi; unfold insideByte; split <;> omega)
    (fun i _ => by unfold insideByte; split <;> decide), Nat.and_zero, zero_mul, add_zero]
  apply bytes_congr
  intro i hi
  unfold insideByte
  split
  · exact Nat.and_two_pow_sub_one_of_lt_two_pow (show a i < 2 ^ 3 from Nat.lt_succ_of_le (ha i hi))
  · rfl

/-- The word `digs` of the complement of `s` is the bytes word with `x` outside the set `s`. -/
theorem complement_digs {s : ℕ} (hs : s < 2 ^ 11) (x : ℕ) :
    digs (2 ^ 14 - 1 - s) x = bytes (outsideByte s x) := by
  rw [bytes_digs]
  apply bytes_congr
  intro i hi
  have hs' : s < 2 ^ 14 := hs.trans_le (by decide)
  rw [show 2 ^ 14 - 1 - s = 2 ^ 14 - (s + 1) by omega, Nat.testBit_two_pow_sub_succ hs']
  simp only [hi, decide_true, Bool.true_and, outsideByte]
  cases s.testBit i <;> rfl

/-- Gives the packed digit test for the bounds outside the sector. -/
theorem outside_check (s : ℕ) (a : ℕ → ℕ)
    (ha : ∀ i < 14, s.testBit i = false → a i ≤ 5) :
    (bytes (fun i => outsideByte s (a i) i) + digs (2 ^ 14 - 1) 2) &&&
      digs (2 ^ 14 - 1) 8 = 0 := by
  have h (i : ℕ) (hi : i < 14) : outsideByte s (a i) i + 2 ≤ 7 := by
    cases hs : s.testBit i
    · have := ha i hi hs
      simpa only [outsideByte, hs, Bool.false_eq_true, ite_false] using Nat.add_le_add_right this 2
    · simp only [outsideByte, hs, ite_true, zero_add]
      decide
  rw [full_digs, full_digs, ← bytes_add, bytes_and (fun i hi => (h i hi).trans_lt (by decide))
    (fun _ _ => by decide)]
  calc
    _ = bytes (fun _ => 0) := by
      apply bytes_congr
      intro i hi
      have hl := h i hi
      generalize outsideByte s (a i) i + 2 = d at hl ⊢
      interval_cases d <;> decide
    _ = 0 := by rw [bytes, pack_zero, zero_mul]

end RowProof
end QED.FourLoop.GroupV.Relations
