/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.RelationSeeds

/-!
# Unpacking Blocks

Proves the packing identities for splitting a word of row data into smaller blocks.
-/

@[expose] public section

open Finset
namespace QED.FourLoop.GroupV.Relations.RowProof

open RelationRowProof

/-- Split a uniform pack into two consecutive parts. -/
theorem pack_append (w n k : ℕ) (v : ℕ → ℕ) :
    pack w (n + k) v =
      pack w n v + pack w k (fun i => v (n + i)) * 2 ^ (w * n) := by
  simp only [pack, sum_range_add, Finset.sum_mul]
  congr 1
  exact sum_congr rfl fun i _ => by rw [Nat.mul_add, pow_add]; ac_rfl

/-- The same sum in row order and in block order. -/
theorem group_sum (a w h k : ℕ) (hh : 0 < h) (v : ℕ → ℕ) :
    (∑ r ∈ range (k * h), v r * 2 ^ (a * (r % h) + w * (r / h))) =
      pack w k (fun j => pack a h (fun i => v (j * h + i))) := by
  induction k with
  | zero => simp only [zero_mul, range_zero, sum_empty, pack]
  | succ k ih =>
    rw [Nat.succ_mul, sum_range_add, ih, pack_last]
    congr 1
    rw [pack, Finset.sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi', add_comm (k * h) i,
      Nat.add_mul_div_right _ _ hh, Nat.div_eq_of_lt hi', zero_add, pow_add, mul_assoc,
      add_comm i (k * h)]

/-- A packing of `k * h` digits is a packing of `k` blocks of `h` digits. -/
theorem pack_group (a h k : ℕ) (hh : 0 < h) (v : ℕ → ℕ) :
    pack a (k * h) v = pack (a * h) k (fun j => pack a h (fun i => v (j * h + i))) := by
  rw [← group_sum a (a * h) h k hh, pack]
  apply sum_congr rfl
  intro i _
  rw [Nat.mul_assoc, ← Nat.mul_add, Nat.mod_add_div]

/-- A packing of two digits. -/
theorem pack_two (w : ℕ) (v : ℕ → ℕ) : pack w 2 v = v 0 + v 1 * 2 ^ w := by
  rw [pack_last w 1, pack_last w 0]
  simp only [pack, range_zero, sum_empty, mul_zero, pow_zero, mul_one, zero_add]

/-- The pack of full fields is the mask of the entire block. -/
theorem full_pack (w k : ℕ) :
    pack w k (fun _ => 2 ^ w - 1) = 2 ^ (w * k) - 1 := by
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    rw [pack_last, ih, Nat.mul_succ, pow_add, Nat.sub_mul, one_mul, mul_comm (2 ^ w)]
    have hp : 0 < (2 : ℕ) ^ (w * k) := by positivity
    have hq : 1 ≤ (2 : ℕ) ^ w := Nat.succ_le_of_lt (by positivity)
    have hh := Nat.mul_le_mul_left (2 ^ (w * k)) hq
    rw [mul_one] at hh
    omega

/-- Appending a number below `2 ^ b` above one below `2 ^ a` gives a number below `2 ^ (a + b)`. -/
theorem append_lt {a b x y : ℕ} (hx : x < 2 ^ a) (hy : y < 2 ^ b) :
    x + y * 2 ^ a < 2 ^ (a + b) := by
  rw [pow_add, mul_comm (2 ^ a)]
  calc
    _ < (y + 1) * 2 ^ a := by
      rw [add_mul, one_mul, add_comm (y * 2 ^ a)]
      exact Nat.add_lt_add_right hx _
    _ ≤ _ := Nat.mul_le_mul_right _ hy

/-- The two unshifted halves and the two shifted halves fit in disjoint fields. -/
theorem spread_block {A B L H : ℕ} (hab : 2 * A ≤ B)
    (hl : L < 2 ^ A) (hh : H < 2 ^ A) :
    let x := L + H * 2 ^ A
    let z := x + x * 2 ^ B
    let m := (2 ^ A - 1) + (2 ^ A - 1) * 2 ^ (A + B)
    z < 2 ^ (2 * (A + B)) ∧ m < 2 ^ (2 * (A + B)) ∧
      z &&& m = L + H * 2 ^ (A + B) := by
  dsimp only
  have ht : (2 : ℕ) ^ A ≤ 2 ^ (A + B) := Nat.pow_le_pow_right (by decide) (by omega)
  have hfull : (2 : ℕ) ^ A - 1 < 2 ^ A := Nat.sub_lt (by positivity) (by decide)
  have hlow : L + H * 2 ^ A < 2 ^ B :=
    (append_lt hl hh).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hzlow : L + H * 2 ^ A + L * 2 ^ B < 2 ^ (A + B) := by
    rw [add_comm A B]
    exact append_lt hlow hl
  have hz : (L + H * 2 ^ A) + (L + H * 2 ^ A) * 2 ^ B =
      (L + H * 2 ^ A + L * 2 ^ B) + H * 2 ^ (A + B) := by
    rw [pow_add]
    ring
  rw [hz, two_mul (A + B)]
  refine ⟨append_lt hzlow (hh.trans_le ht), append_lt (hfull.trans_le ht)
      (hfull.trans_le ht), ?_⟩
  rw [land_lane _ _ _ _ _ hzlow (hfull.trans_le ht),
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hh]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show A ≤ B by omega)
  rw [hd, pow_add]
  rw [show L + H * 2 ^ A + L * (2 ^ A * 2 ^ d) = L + (H + L * 2 ^ d) * 2 ^ A by ring,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]

end QED.FourLoop.GroupV.Relations.RowProof
