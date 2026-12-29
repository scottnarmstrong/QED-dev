/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.MoveKeys
public import QED.FourLoop.GroupV.Relations.MoveLanes

/-!
# Move Test Lanes

Decodes packed polynomial terms into the lanes used by the momentum-move templates.
-/

@[expose] public section

open Finset QED.DimReg.GaussCert QED.Algebra.CompactCert

namespace QED.FourLoop.GroupV.Relations.MoveTestProof

open MoveRowProof (pack pack_lt digit digit_land)

/-- Decodes the exponent shifts in a packed key. -/
def keyShift (k : ℕ) : List ℤ := (List.range 14).map fun a => -(digit 8 k a : ℤ)

/-- The lane for a contribution at the source label. -/
def ownLane : LnM := ⟨true, false, 1, List.replicate 14 0⟩

/-- Decodes a packed polynomial term into an image lane. -/
def imageLane (x : ℕ) : LnM :=
  if wordNeg x ≤ wordPos x then
    ⟨false, true, wordPos x - wordNeg x, keyShift (wordKey x)⟩
  else
    ⟨false, false, wordNeg x - wordPos x, keyShift (wordKey x)⟩

/-- The lane of an image is not at the own label. -/
@[simp] theorem imageLane_own (x : ℕ) : (imageLane x).own = false := by
  unfold imageLane
  split <;> rfl

/-- The shifts of an image lane are those of the key of the term. -/
@[simp] theorem imageLane_sh (x : ℕ) : (imageLane x).sh = keyShift (wordKey x) := by
  unfold imageLane
  split <;> rfl

/-- The signed coefficient of an image lane is minus the coefficient of the term. -/
theorem imageLane_coeff (x : ℕ) : sgn (imageLane x).neg * (imageLane x).c = -wordCoeff x := by
  unfold imageLane wordCoeff
  split <;> simp only [sgn, ite_true, ite_false, Bool.false_eq_true, neg_one_mul, one_mul] <;> omega

/-- If the "or" of a list of words has no bits in a mask, then no word of the list has. -/
theorem word_mask {l : List ℕ} {z : ℕ} (h : lorL l &&& z = 0) :
    ∀ x ∈ l, x &&& z = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change (a ||| lorL l) &&& z = 0 at h
    rw [Nat.and_or_distrib_right, Nat.or_eq_zero_iff] at h
    exact List.forall_mem_cons.mpr ⟨h.1, ih h.2⟩

private theorem word_small_fields (x : ℕ) (h : x &&& 0xffff0000ffff0000 = 0) :
    wordPos x < 65536 ∧ wordNeg x < 65536 := by
  have hh (i : ℕ) (hi : digit 16 0xffff0000ffff0000 i = 65535) : digit 16 x i = 0 := by
    have he := congrArg (fun y => digit 16 y i) h
    rw [digit_land, hi, show digit 16 0 i = 0 by simp [MoveRowProof.digit]] at he
    have ha : digit 16 x i &&& 65535 = digit 16 x i :=
      Nat.and_two_pow_sub_one_of_lt_two_pow (n := 16) (Nat.mod_lt _ (Nat.two_pow_pos _))
    rw [ha] at he
    exact he
  have hn := hh 1 (by decide)
  have hp := hh 3 (by decide)
  change x / 65536 % 65536 = 0 at hn
  change x / 281474976710656 % 65536 = 0 at hp
  unfold wordPos wordNeg
  omega

/-- A term whose coefficient fields are below `2 ^ 16` gives a lane with a coefficient below `2 ^
16`. -/
theorem imageLane_small (x : ℕ) (h : x &&& 0xffff0000ffff0000 = 0) :
    (imageLane x).c < 2 ^ 16 := by
  obtain ⟨hp, hn⟩ := word_small_fields x h
  unfold imageLane
  split
  · change wordPos x - wordNeg x < 65536
    omega
  · change wordNeg x - wordPos x < 65536
    omega

/-- The shifts of a small key are 14 numbers that are not positive and whose sum is at least
minus the number of factors. -/
theorem keyShift_properties {r k : ℕ} (hr : r ≤ 6) (hk : SmallKey r k) :
    (keyShift k).length = 14 ∧ (∀ a ∈ keyShift k, a ≤ 0) ∧ -(keyShift k).sum ≤ (r : ℤ) := by
  obtain ⟨l, hl, hlt, rfl⟩ := hk
  refine ⟨by simp [keyShift], ?_, ?_⟩
  · intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    omega
  · have he : keyShift (powerKey l) = (List.range 14).map fun i => -(l.count i : ℤ) := by
      apply List.map_congr_left
      intro i hi
      rw [powerKey_digit hlt (hl.trans hr) (List.mem_range.mp hi)]
    rw [he, MoveRowProof.list_range_sum, sum_neg_distrib, neg_neg, ← Nat.cast_sum, sum_counts hlt]
    exact_mod_cast hl

private theorem shB_snoc (l : List ℤ) (x : ℤ) : shB (l ++ [x]) = shB l + x * 256 ^ l.length := by
  induction l with
  | nil => simp [shB]
  | cons y l ih =>
    change y + 256 * shB (l ++ [x]) = (y + 256 * shB l) + x * 256 ^ (l.length + 1)
    rw [ih, pow_succ]
    ring

private theorem shB_range (f : ℕ → ℤ) (n : ℕ) :
    shB ((List.range n).map f) = ∑ a ∈ range n, f a * 256 ^ a := by
  induction n with
  | zero => simp [shB]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, shB_snoc, List.length_map,
      List.length_range, ih, sum_range_succ]

private theorem shB_keyShift {r k : ℕ} (hr : r ≤ 6) (hk : SmallKey r k) :
    shB (keyShift k) = -(k : ℤ) := by
  obtain ⟨l, hl, hlt, rfl⟩ := hk
  rw [keyShift, shB_range]
  conv_rhs => rw [powerKey_pack hlt, pack, Nat.cast_sum, ← sum_neg_distrib]
  apply sum_congr rfl
  intro a ha
  rw [powerKey_digit hlt (hl.trans hr) (mem_range.mp ha), Nat.cast_mul, Nat.cast_pow, pow_mul]
  push_cast
  ring

private theorem shB_replicate_zero (n : ℕ) : shB (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change 0 + 256 * shB (List.replicate n 0) = 0
    simp [ih]

private theorem allDigs_two : digs (2 ^ 14 - 1) 2 = 0x2020202020202020202020202020000 := by
  decide +kernel

/-- Encodes the label and sign contributions of a lane before adding its coefficient. -/
def laneBase (j : ℕ) (l : LnM) : ℤ :=
  ((digs (2 ^ 14 - 1) 2 + j * 2 ^ 133 : ℕ) : ℤ) + shB l.sh * 2 ^ 16

/-- Encodes a lane as an integer at the given image index. -/
def laneValue (j : ℕ) (l : LnM) : ℤ :=
  ((digs (2 ^ 14 - 1) 2 + j * 2 ^ 133 + l.c + (if l.neg then 2 ^ 190 else 0) : ℕ) : ℤ) +
    shB l.sh * 2 ^ 16

/-- A lane with a nonnegative label word has a nonnegative value. -/
theorem laneValue_nonneg {j : ℕ} {l : LnM} (h : 0 ≤ laneBase j l) : 0 ≤ laneValue j l := by
  unfold laneBase at h
  unfold laneValue
  push_cast
  push_cast at h
  omega

/-- The label word of the lane at the source label is nonnegative. -/
theorem ownLane_nonneg : 0 ≤ laneBase 0 ownLane := by
  change 0 ≤ ((digs (2 ^ 14 - 1) 2 + 0 * 2 ^ 133 : ℕ) : ℤ) + shB (List.replicate 14 0) * 2 ^ 16
  simp only [shB_replicate_zero, zero_mul, add_zero, Int.natCast_nonneg]

/-- The label word of an image lane at a positive index is nonnegative. -/
theorem imageLane_nonneg {r x j : ℕ} (hr : r ≤ 6) (hk : SmallKey r (wordKey x)) (hj : 0 < j) :
    0 ≤ laneBase j (imageLane x) := by
  rw [laneBase, imageLane_sh, shB_keyShift hr hk]
  have hkey : wordKey x < 2 ^ 112 := by
    obtain ⟨l, hl, hlt, he⟩ := hk
    rw [← he, powerKey_pack hlt]
    exact pack_lt 8 14 _ fun _ _ => List.count_le_length.trans_lt ((hl.trans hr).trans_lt
      (by decide))
  have hh : wordKey x * 2 ^ 16 ≤ j * 2 ^ 133 := by
    calc
      _ ≤ 2 ^ 112 * 2 ^ 16 := Nat.mul_le_mul_right _ hkey.le
      _ ≤ 2 ^ 133 := by decide
      _ ≤ _ := Nat.le_mul_of_pos_left _ hj
  have hi : ((wordKey x : ℕ) : ℤ) * (2 ^ 16) ≤ ((j * 2 ^ 133 : ℕ) : ℤ) := by exact_mod_cast hh
  rw [neg_mul, ← sub_eq_add_neg]
  exact sub_nonneg.mpr (hi.trans (by exact_mod_cast Nat.le_add_left (j * 2 ^ 133) _))

/-- Identifies the packed image word with the encoding of the corresponding lane. -/
theorem lane1_encode {x j r : ℕ} (hr : r ≤ 6) (hk : SmallKey r (wordKey x)) :
    lane1 x j = (laneValue j (imageLane x)).toNat := by
  rw [laneValue, imageLane_sh, shB_keyShift hr hk, neg_mul, ← sub_eq_add_neg]
  have he : (wordKey x : ℤ) * 2 ^ 16 = ((wordKey x * 2 ^ 16 : ℕ) : ℤ) := by push_cast; rfl
  rw [he, Int.toNat_sub, allDigs_two]
  change (0x2020202020202020202020202020000 + (j <<< 133) +
      Bool.rec ((x &&& 0xffffffff) - ((x &&& 0xffffffffffffffff) >>> 32))
        (((x &&& 0xffffffffffffffff) >>> 32) - (x &&& 0xffffffff) + (1 <<< 190))
        (Nat.ble (x &&& 0xffffffff) ((x &&& 0xffffffffffffffff) >>> 32))) -
       ((x >>> 64) <<< 16) = _
  rw [word_neg_bits, word_pos_bits, word_key_bits]
  simp only [Nat.shiftLeft_eq, one_mul]
  by_cases h : wordNeg x ≤ wordPos x
  · rw [imageLane, ite_eq_left h, Nat.ble_eq.mpr h]
    change (0x2020202020202020202020202020000 + j * 2 ^ 133 + (wordPos x - wordNeg x + 2 ^ 190)) -
      wordKey x * 2 ^ 16 =
      (0x2020202020202020202020202020000 + j * 2 ^ 133 + (wordPos x - wordNeg x) + 2 ^ 190) -
        wordKey x * 2 ^ 16
    simp only [Nat.add_assoc]
  · have hb : Nat.ble (wordNeg x) (wordPos x) = false := Bool.eq_false_iff.mpr fun ht =>
      h (Nat.ble_eq.mp ht)
    rw [imageLane, ite_eq_right h, hb]
    simp only [Bool.false_eq_true, ite_false, add_zero]

/-- The value of the lane at the source label, as a number. -/
theorem ownLane_value : (laneValue 0 ownLane).toNat = 0x2020202020202020202020202020000 + 1 := by
  change (((digs (2 ^ 14 - 1) 2 + 0 * 2 ^ 133 + 1 + 0 : ℕ) : ℤ) +
    shB (List.replicate 14 0) * 2 ^ 16).toNat = _
  simp only [shB_replicate_zero, zero_mul, add_zero, Int.toNat_natCast, allDigs_two]

end QED.FourLoop.GroupV.Relations.MoveTestProof
