/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedTargetLanes
public import QED.FourLoop.LineTrace.PackedHostSums

/-! # What one lane of the stored rows contains -/

@[expose] public section

open Finset QED.FourLoop.LineTrace.Packed
open QED.FourLoop.GroupV.Relations.MoveRowProof
namespace QED.FourLoop.LineTrace.PackedSound
theorem V217 : PackedTest.V = 217 := rfl
theorem w296 : PackedTest.w = 296 := rfl
theorem E43 : PackedTest.E = 43 := rfl
theorem bd31 : PackedTest.bd = 31 := rfl
attribute [local irreducible] PackedTest.w PackedTest.V PackedTest.K PackedTest.E PackedTest.bd

/-! ### The operations on all lanes -/
theorem field_pack {N a k b : ℕ} {r : ℕ → ℕ} (hr : ∀ i < N, r i < 2 ^ PackedTest.w) (ha : a + k ≤
    PackedTest.w) :
    PackedTest.field (PackedTest.U N) (pack PackedTest.w N r) a k b = pack PackedTest.w N fun i =>
        r i / 2 ^ a % 2 ^ k * 2 ^ b := by
  have hz : pack PackedTest.w N r &&& (PackedTest.U N * (PackedTest.low k <<< a)) =
      pack PackedTest.w N fun i => r i / 2 ^ a % 2 ^ k * 2 ^ a := by
    rw [U_mul, land_pack hr]
    · refine pack_congr _ _ fun i _ => ?_
      rw [low_eq', Nat.shiftLeft_eq, and_shift, Nat.and_two_pow_sub_one_eq_mod]
    · intro i _
      rw [low_eq', Nat.shiftLeft_eq]
      refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right two_pos ha)
      rw [add_comm, pow_add]
      exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (by positivity) one_pos) (by positivity)
  change PackedTest.cif (Nat.ble a b)
      ((pack PackedTest.w N r &&& (PackedTest.U N * (PackedTest.low k <<< a))) <<< (b - a))
    ((pack PackedTest.w N r &&& (PackedTest.U N * (PackedTest.low k <<< a))) >>> (a - b)) = _
  rw [hz]
  cases h : Nat.ble a b with
  | true =>
    change _ <<< (b - a) = _
    rw [Nat.shiftLeft_eq, ← pack_mul]
    refine pack_congr _ _ fun i _ => ?_
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (Nat.le_of_ble_eq_true h)]
  | false =>
    change _ >>> (a - b) = _
    have h1 : b ≤ a := by
      by_contra h2
      rw [Nat.ble_eq_true_of_le (by omega)] at h; exact Bool.false_ne_true h.symm
    have h2 : (pack PackedTest.w N fun i => r i / 2 ^ a % 2 ^ k * 2 ^ a) =
        (pack PackedTest.w N fun i => r i / 2 ^ a % 2 ^ k * 2 ^ b) * 2 ^ (a - b) := by
      rw [← pack_mul]
      refine pack_congr _ _ fun i _ => ?_
      rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' h1]
    rw [h2, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (by positivity)]

theorem fields_pack {N a k b t : ℕ} {r : ℕ → ℕ} (hr : ∀ i < N, r i < 2 ^ PackedTest.w) (n : ℕ)
    (ha : a + k * n ≤ PackedTest.w) :
    PackedTest.fields (PackedTest.U N) (pack PackedTest.w N r) a k b t n =
      pack PackedTest.w N fun i => ∑ j ∈ range n, r i / 2 ^ (a + k * j) % 2 ^ k * 2 ^ (b + t * j) :=
          by
  induction n with
  | zero => exact (pack_zero _ _).symm
  | succ n ih =>
    change PackedTest.fields (PackedTest.U N) (pack PackedTest.w N r) a k b t n + PackedTest.field
        (PackedTest.U N) (pack PackedTest.w N r) (a + k * n) k (b + t * n) = _
    rw [ih (by rw [Nat.mul_succ] at ha; omega), field_pack hr (by rw [Nat.mul_succ] at ha; omega),
        ← pack_add]
    exact pack_congr _ _ fun i _ => (sum_range_succ _ _).symm

theorem every_eq (c b t n : ℕ) : PackedTest.every c b t n = ∑ j ∈ range n, c * 2 ^ (b + t * j) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih, ← Nat.shiftLeft_eq]; rfl

/-- 1 for a row that is there. -/
def is1 (r : ℕ) : ℕ := if r = 0 then 0 else 1
theorem there_pack {N : ℕ} {r : ℕ → ℕ} (hr : ∀ i < N, r i < 2 ^ 256) :
    PackedTest.there (PackedTest.U N) (pack PackedTest.w N r) = pack PackedTest.w N fun i =>
        is1 (r i) := by
  change ((pack PackedTest.w N r + PackedTest.U N * PackedTest.low 256) &&&
      (PackedTest.U N <<< 256)) >>> 256 = _
  have h1 : (2 : ℕ) ^ 256 + 2 ^ 256 ≤ 2 ^ PackedTest.w := by rw [w296]; decide +kernel
  have hp : (0 : ℕ) < 2 ^ 256 := by positivity
  rw [Nat.shiftLeft_eq, U_mul, U_mul, ← pack_add, low_eq', land_pack]
  · have h2 : (pack PackedTest.w N fun i => (r i + (2 ^ 256 - 1)) &&& 2 ^ 256) =
        (pack PackedTest.w N fun i => is1 (r i)) * 2 ^ 256 := by
      rw [← pack_mul]
      refine pack_congr _ _ fun i hi => ?_
      have h3 := and_shift (r i + (2 ^ 256 - 1)) 1 256
      rw [one_mul] at h3
      rw [h3]
      congr 1
      have h4 := hr i hi
      by_cases h : r i = 0
      · rw [h, is1, ite_eq_left rfl, Nat.div_eq_of_lt (by omega)]; rfl
      · rw [is1, ite_eq_right h, show r i + (2 ^ 256 - 1) = (r i - 1) + 1 *
            2 ^ 256 by omega, Nat.add_mul_div_right _ _ hp,
          Nat.div_eq_of_lt (by omega)]; rfl
    rw [h2, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ hp]
  · intro i hi; have := hr i hi; omega
  · intro i _; omega

/-! ### The number of a row -/
/-- The coefficients, each with `2 ^ 23` added, in fields of 31 bits. -/
def rawCo (r : ℕ) : ℕ := ∑ j ∈ range 7, r / 2 ^ (72 + 24 * j) % 2 ^ 24 * 2 ^ (0 + PackedTest.bd * j)
/-- The digits of the label at the places of the key. -/
def rawKey (r : ℕ) : ℕ := (∑ j ∈ range 8, r / 2 ^ (0 + 4 * j) % 2 ^ 4 * 2 ^ (PackedTest.V + 5 * j))
    +
  ∑ j ∈ range 6, r / 2 ^ (32 + 4 * j) % 2 ^ 4 * 2 ^ (PackedTest.V + PackedTest.E + 5 * j)
/-- `2 ^ 23` in each field. -/
def allCo : ℕ := ∑ j ∈ range 7, 8388608 * 2 ^ (0 + PackedTest.bd * j)
/-- 15 in each field of the key. -/
def allKey : ℕ := (∑ j ∈ range 8, 15 * 2 ^ (PackedTest.V + 5 * j)) + ∑ j ∈ range 6, 15 *
    2 ^ (PackedTest.V + PackedTest.E + 5 * j)
/-- **The lane of the row `r`.** -/
def rowLane (r : ℕ) : ℕ := (rawCo r + is1 r * 2 ^ PackedTest.V - is1 r * allCo) % 2 ^ PackedTest.V +
    (is1 r * allKey - rawKey r)

theorem rawCo_lt (r : ℕ) : rawCo r < 2 ^ PackedTest.V := by
  have h : rawCo r ≤ ∑ j ∈ range 7, (2 ^ 24 - 1) * 2 ^ (0 + PackedTest.bd * j) :=
    sum_le_sum fun j _ => Nat.mul_le_mul_right _
        (Nat.le_sub_one_of_lt (Nat.mod_lt _ (by positivity)))
  refine h.trans_lt ?_
  rw [V217, bd31]; decide +kernel
theorem allCo_le : allCo ≤ 2 ^ PackedTest.V := by rw [allCo, V217, bd31]; decide +kernel
theorem is1_le (r : ℕ) : is1 r ≤ 1 := by rw [is1]; split_ifs <;> omega
theorem rawKey_le (r : ℕ) : rawKey r ≤ is1 r * allKey := by
  by_cases h : r = 0
  · subst h; simp [rawKey, is1]
  · rw [is1, ite_eq_right h, one_mul, rawKey, allKey]
    exact Nat.add_le_add (sum_le_sum fun j _ => Nat.mul_le_mul_right _
        (Nat.le_of_lt_succ (Nat.mod_lt _ (by positivity))))
      (sum_le_sum fun j _ => Nat.mul_le_mul_right _
          (Nat.le_of_lt_succ (Nat.mod_lt _ (by positivity))))
theorem co_le (r : ℕ) : is1 r * allCo ≤ rawCo r + is1 r * 2 ^ PackedTest.V :=
  (Nat.mul_le_mul_left _ allCo_le).trans (Nat.le_add_left _ _)
theorem co_lt (r : ℕ) : rawCo r + is1 r * 2 ^ PackedTest.V - is1 r * allCo < 2 ^ PackedTest.w := by
  have h1 := rawCo_lt r
  have h2 := Nat.mul_le_mul_right (2 ^ PackedTest.V) (is1_le r)
  have h3 : 2 ^ PackedTest.V + 2 ^ PackedTest.V ≤ 2 ^ PackedTest.w := by
    rw [V217, w296]
    decide +kernel
  omega

theorem laneOf_pack {N : ℕ} {r : ℕ → ℕ} (hr : ∀ i < N, r i < 2 ^ 256) :
    PackedTest.laneOf (PackedTest.U N) (pack PackedTest.w N r) (PackedTest.there (PackedTest.U N)
        (pack PackedTest.w N r)) = pack PackedTest.w N fun i => rowLane (r i) := by
  have hw (i : ℕ) (hi : i < N) : r i < 2 ^ PackedTest.w :=
      (hr i hi).trans (by rw [w296]; decide +kernel)
  have hV : 2 ^ PackedTest.V - 1 < 2 ^ PackedTest.w := by rw [V217, w296]; decide +kernel
  rw [there_pack hr]
  change ((PackedTest.fields (PackedTest.U N) (pack PackedTest.w N r) 72 24 0 PackedTest.bd 7 +
      (pack PackedTest.w N fun i => is1 (r i)) <<< PackedTest.V -
      (pack PackedTest.w N fun i => is1 (r i)) * PackedTest.every 8388608 0 PackedTest.bd 7) &&&
          (PackedTest.U N * PackedTest.low PackedTest.V)) +
    ((pack PackedTest.w N fun i => is1 (r i)) * (PackedTest.every 15 PackedTest.V 5 8 +
        PackedTest.every 15 (PackedTest.V + PackedTest.E) 5 6) -
      (PackedTest.fields (PackedTest.U N) (pack PackedTest.w N r) 0 4 PackedTest.V 5 8 +
          PackedTest.fields (PackedTest.U N) (pack PackedTest.w N r) 32 4 (PackedTest.V +
          PackedTest.E) 5 6)) = _
  rw [fields_pack hw 7 (by rw [w296]; norm_num), fields_pack hw 8 (by rw [w296]; norm_num),
      fields_pack hw 6 (by rw [w296]; norm_num),
    every_eq, every_eq, every_eq, Nat.shiftLeft_eq, ← pack_mul, ← pack_mul, ← pack_mul, ← pack_add,
        ← pack_add]
  change ((pack PackedTest.w N fun i => rawCo (r i) + is1 (r i) * 2 ^ PackedTest.V)
      - (pack PackedTest.w N fun i => is1 (r i) * allCo) &&& PackedTest.U N *
      PackedTest.low PackedTest.V) +
    ((pack PackedTest.w N fun i => is1 (r i) * allKey) - pack PackedTest.w N fun i => rawKey (r i))
        = _
  rw [pack_sub fun i _ => co_le (r i), pack_sub fun i _ => rawKey_le (r i), low_eq', U_mul,
    land_pack (fun i _ => co_lt (r i)) fun _ _ => hV, ← pack_add]
  refine pack_congr _ _ fun i _ => ?_
  rw [Nat.and_two_pow_sub_one_eq_mod]; rfl
end QED.FourLoop.LineTrace.PackedSound
