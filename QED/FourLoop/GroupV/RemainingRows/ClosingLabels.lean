/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.ClosingRowBounds
public import QED.FourLoop.GroupV.RemainingRows.PackedFields

/-!
# The labels of a closing record in the form of the hosts

A closing record stores the labels of its 32 rows as one number, with 128 bits for a row and one
byte for a power. The hosts have 4 bits for a power. `hostLabels` brings all labels of a record to
the form of the hosts at once: in each step two neighbouring groups of powers move together. The
result for each row is the label `Relations.unp` (`rowLabel_eq_unp`).
-/

open Finset
open QED.FourLoop.GroupV.Relations
open QED.FourLoop.GroupV.Relations.MoveRowProof

@[expose] public section

namespace QED.FourLoop.GroupV.RemainingRows

/-- The lower half of each of `m` fields of `2 h` bits. -/
def lowerHalves (h m : ℕ) : ℕ :=
  Nat.mul (ones (Nat.mul 2 h) m) (Nat.sub (Nat.pow 2 h) 1)

/-- In each of `m` fields of `2 h` bits the upper half moves down by `s` bits and is added to the
lower half. -/
def joinHalves (h s m X : ℕ) : ℕ :=
  Nat.add (Nat.land X (lowerHalves h m))
    (Nat.div (Nat.land X (Nat.mul (lowerHalves h m) (Nat.pow 2 h))) (Nat.pow 2 s))

/-- The labels of the 32 rows with 4 bits for a power, not yet with the right constant. -/
def hostLabels (u : ℕ) : ℕ :=
  joinHalves 64 32 32 (joinHalves 32 16 64 (joinHalves 16 8 128 (joinHalves 8 4 256 u)))

/-- The label of the row `r`, from the number `Y = hostLabels u`: the powers of a table are larger
by two than those of the hosts. -/
def rowLabel (Y r : ℕ) : ℕ :=
  Nat.sub (Nat.mod (Nat.div Y (Nat.pow 2 (Nat.mul 128 r))) (Nat.pow 2 128)) 0x22222222222222

/-- The lower half of a field. -/
private theorem digit_land_lower (h X i : ℕ) :
    digit (2 * h) X i &&& (2 ^ h - 1) = digit h X (2 * i) := by
  rw [Nat.and_two_pow_sub_one_eq_mod, digit, digit, two_mul h, pow_add,
    Nat.mod_mod_of_dvd _ (Dvd.intro _ rfl)]
  congr 3
  ring

/-- The upper half of a field. -/
private theorem digit_land_upper (h X i : ℕ) :
    digit (2 * h) X i &&& ((2 ^ h - 1) * 2 ^ h) = digit h X (2 * i + 1) * 2 ^ h := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, digit, digit, Nat.testBit_mod_two_pow,
    Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  by_cases hb : h ≤ b
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hb
    have e : h + j - h = j := by omega
    have e1 : h + j + 2 * h * i = j + h * (2 * i + 1) := by ring
    rw [e, e1]
    by_cases hj : j < h
    · have : h + j < 2 * h := by omega
      simp [hj, this]
    · simp [hj]
  · simp [hb]

/-- **One step**: the fields after it. -/
private theorem digit_joinHalves {h s m : ℕ} (hh : 0 < h) (hs : s ≤ h) (X i : ℕ) (hi : i < m) :
    digit (2 * h) (joinHalves h s m X) i =
      digit h X (2 * i) + digit h X (2 * i + 1) * 2 ^ (h - s) := by
  have hp : (2 : ℕ) ^ h - 1 < 2 ^ (2 * h) :=
    (Nat.sub_lt (Nat.two_pow_pos h) one_pos).trans_le
      (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left h two_pos))
  have hq : ((2 : ℕ) ^ h - 1) * 2 ^ h < 2 ^ (2 * h) := by
    rw [two_mul, pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos h) one_pos) (Nat.two_pow_pos h)
  have h1 : lowerHalves h m = pack (2 * h) m fun _ => 2 ^ h - 1 :=
    repeated _ _ _ (show 0 < 2 * h by omega)
  have h2 : lowerHalves h m * 2 ^ h = pack (2 * h) m fun _ => (2 ^ h - 1) * 2 ^ h := by
    rw [h1, ← pack_mul]
  have h3 : joinHalves h s m X = pack (2 * h) m fun i =>
      digit h X (2 * i) + digit h X (2 * i + 1) * 2 ^ (h - s) := by
    change (X &&& lowerHalves h m) + (X &&& (lowerHalves h m * 2 ^ h)) / 2 ^ s = _
    rw [h2, h1, land_pack _ _ _ _ fun _ _ => hp, land_pack _ _ _ _ fun _ _ => hq, pack_add]
    congr 1
    · exact pack_congr _ _ fun i _ => digit_land_lower h X i
    · rw [pack_congr (g := fun i => digit h X (2 * i + 1) * 2 ^ (h - s) * 2 ^ s) _ _ fun i _ => by
        rw [digit_land_upper, mul_assoc, ← pow_add, Nat.sub_add_cancel hs], pack_mul,
        Nat.mul_div_cancel _ (Nat.two_pow_pos s)]
  rw [h3, digit_pack _ _ _ (fun j _ => ?_), ite_eq_left hi]
  have ha : digit h X (2 * j) < 2 ^ h := Nat.mod_lt _ (Nat.two_pow_pos h)
  have hb : digit h X (2 * j + 1) + 1 ≤ 2 ^ h := Nat.mod_lt _ (Nat.two_pow_pos h)
  have hc : (2 : ℕ) ^ (h - s) ≤ 2 ^ h := Nat.pow_le_pow_right two_pos (Nat.sub_le h s)
  have hd := Nat.mul_le_mul hb hc
  have he := Nat.mul_le_mul_left (digit h X (2 * j + 1)) hc
  rw [two_mul h, pow_add]
  rw [add_mul, one_mul] at hd
  nlinarith

/-- All four steps: the bytes of the row `r` with 4 bits for each place. -/
private theorem digit_hostLabels (u : ℕ) {r : ℕ} (hr : r < 32) :
    digit 128 (hostLabels u) r = ∑ a ∈ range 16, digit 8 u (16 * r + a) * 16 ^ a := by
  have h1 (X i : ℕ) (hi : i < 256) : digit 16 (joinHalves 8 4 256 X) i = _ :=
    digit_joinHalves (by decide) (by decide) X i hi
  have h2 (X i : ℕ) (hi : i < 128) : digit 32 (joinHalves 16 8 128 X) i = _ :=
    digit_joinHalves (by decide) (by decide) X i hi
  have h3 (X i : ℕ) (hi : i < 64) : digit 64 (joinHalves 32 16 64 X) i = _ :=
    digit_joinHalves (by decide) (by decide) X i hi
  have h4 (X i : ℕ) (hi : i < 32) : digit 128 (joinHalves 64 32 32 X) i = _ :=
    digit_joinHalves (by decide) (by decide) X i hi
  rw [hostLabels, h4 _ _ hr, h3 _ _ (by omega), h3 _ _ (by omega), h2 _ _ (by omega),
    h2 _ _ (by omega), h2 _ _ (by omega), h2 _ _ (by omega), h1 _ _ (by omega), h1 _ _ (by omega),
    h1 _ _ (by omega), h1 _ _ (by omega), h1 _ _ (by omega), h1 _ _ (by omega), h1 _ _ (by omega),
    h1 _ _ (by omega)]
  simp only [sum_range_succ, sum_range_zero]
  ring_nf

/-- The byte `a` of the row `r`. -/
private theorem digit_uRow (u r : ℕ) {a : ℕ} (ha : a < 16) :
    digit 8 (uRow u r) a = digit 8 u (16 * r + a) := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [digit, digit, uRow, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, show b + 8 * a + 128 * r = b + 8 * (16 * r + a) by ring]
  by_cases hb : b < 8
  · have : b + 8 * a < 128 := by omega
    simp [hb, this]
  · simp [hb]

/-- **The label of a row** of a closing record in the form of the hosts. The powers and the number
of the family are in range, and the family is the host. -/
theorem rowLabel_eq_unp {fam : List ℕ} {u r : ℕ} (hr : r < 32) (h : uRow u r < 2 ^ 117)
    (hf : fam.getD (uRow u r / 2 ^ 112) 0 = uRow u r / 2 ^ 112)
    (h2 : ∀ a < 14, 2 ≤ digit 8 (uRow u r) a) :
    rowLabel (hostLabels u) r = Relations.unp fam (uRow u r) := by
  change digit 128 (hostLabels u) r - 0x22222222222222 = _
  rw [digit_hostLabels u hr, sum_congr rfl fun a ha => by rw [← digit_uRow u r (mem_range.1 ha)],
    Relations.unp, hf]
  generalize uRow u r = L at h h2 ⊢
  have h15 : digit 8 L 15 = 0 := by
    rw [digit, Nat.div_eq_of_lt (h.trans (by norm_num)), Nat.zero_mod]
  have h14 : digit 8 L 14 = L / 2 ^ 112 :=
    Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by norm_num)).2 (h.trans (by norm_num)))
  have e : ∑ a ∈ range 14, digit 8 L a * 16 ^ a =
      ∑ a ∈ range 14, (L / 2 ^ (8 * a) % 256 - 2) * 16 ^ a + 0x22222222222222 := by
    rw [show 0x22222222222222 = ∑ a ∈ range 14, 2 * 16 ^ a by decide, ← sum_add_distrib]
    refine sum_congr rfl fun a ha => ?_
    rw [← add_mul]
    congr 1
    exact (Nat.sub_add_cancel (h2 a (mem_range.1 ha))).symm
  rw [sum_range_succ, sum_range_succ, h15, h14, e]
  omega

end QED.FourLoop.GroupV.RemainingRows
