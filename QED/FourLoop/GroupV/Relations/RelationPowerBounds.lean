/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.ClosingRowBounds

/-!
# Relation Power Bounds

Extracts bounds on the exponents and labels of packed relation rows.
-/

@[expose] public section

open Finset
namespace QED.FourLoop.GroupV.Relations.RowProof

open RelationRowProof

/-- Keeps the byte value at indices outside the sector. -/
def outsideByte (s x i : ℕ) : ℕ := if s.testBit i then 0 else x

/-- The product of `notS s` with `x` is the packing of `x` in the bytes outside the set `s`. -/
theorem notS_mul (s x : ℕ) : notS s * x = pack 8 14 (outsideByte s x) := by
  have h : notS s = pack 8 14 (outsideByte s 1) := by
    rw [notS, list_range_sum, pack]
    apply sum_congr rfl
    intro i _
    unfold outsideByte
    split
    · rw [zero_mul]
    · rw [one_mul, show (256 : ℕ) = 2 ^ 8 by rfl, ← pow_mul]
  rw [h, ← pack_mul]
  apply pack_congr
  intro i _
  unfold outsideByte
  split
  · rw [zero_mul]
  · rw [one_mul]

/-- The bitwise "and" of two packings is the packing of the digitwise "and". -/
theorem pack_and_pack {w n : ℕ} {a b : ℕ → ℕ}
    (ha : ∀ i < n, a i < 2 ^ w) (hb : ∀ i < n, b i < 2 ^ w) :
    pack w n a &&& pack w n b = pack w n (fun i => a i &&& b i) := by
  rw [land_pack _ _ _ _ hb]
  exact pack_congr fun i hi => by rw [digit_pack ha hi]

/-- Selects the reserved bits of a packed relation row. -/
private def relGuard (i : ℕ) : ℕ := if i < 14 then 248 else 255
/-- Places a family number in the family field of a relation row. -/
private def relFamily (f i : ℕ) : ℕ := if i = 14 then f else 0

private theorem guard_eq :
    (0xfffff8f8f8f8f8f8f8f8f8f8f8f8f8f8 : ℕ) = pack 8 16 relGuard := by
  decide +kernel

private theorem join_family (f : ℕ) (a : ℕ → ℕ) :
    pack 8 16 (fun i => if i < 14 then a i else relFamily f i) =
      pack 8 14 a + f * 2 ^ 112 := by
  change pack 8 (14 + 2) _ = _
  have hlo : pack 8 14 (fun i => if i < 14 then a i else relFamily f i) =
      pack 8 14 a := pack_congr fun i hi => ite_eq_left hi
  have htail :
      pack 8 2 (fun i => if 14 + i < 14 then a (14 + i) else relFamily f (14 + i)) = f := by
    rw [pack_two]
    change (if 14 < 14 then a 14 else relFamily f 14) +
      (if 15 < 14 then a 15 else relFamily f 15) * 2 ^ 8 = f
    rw [ite_eq_right (by decide : ¬ (14 : ℕ) < 14), ite_eq_right (by decide : ¬ (15 : ℕ) < 14)]
    simp only [relFamily, ite_true, ite_eq_right (by decide : (15 : ℕ) ≠ 14), zero_mul, add_zero]
  rw [pack_append, hlo, htail]

private theorem family_pack (f : ℕ) : f * 2 ^ 112 = pack 8 16 (relFamily f) := by
  have h : pack 8 16 (relFamily f) =
      pack 8 16 (fun i => if i < 14 then 0 else relFamily f i) := by
    apply pack_congr
    intro i _
    by_cases hi : i < 14
    · simp only [ite_eq_left hi, relFamily, ite_eq_right (by omega : i ≠ 14)]
    · exact (ite_eq_right hi).symm
  rw [h, join_family, pack_zero, zero_add]

private theorem relU_tests {s f n u : ℕ} (h : relU (notS s) f n u = true) :
    f ≤ 31 ∧ n ≤ 32 ∧
      u &&& (o128 * 0xfffff8f8f8f8f8f8f8f8f8f8f8f8f8f8) =
        o128 % 2 ^ (128 * n) * (f * 2 ^ 112) ∧
      (u + o128 * (2 * notS s)) &&& (o128 * (8 * notS s)) = 0 := by
  unfold relU at h
  obtain ⟨hf, h⟩ := brec2 h
  obtain ⟨hn, h⟩ := brec2 h
  obtain ⟨hg, ha⟩ := brec2 h
  change Nat.beq (u &&& (o128 * 0xfffff8f8f8f8f8f8f8f8f8f8f8f8f8f8))
    (o128 % 2 ^ (128 * n) * (f <<< 112)) = true at hg
  rw [Nat.shiftLeft_eq] at hg
  exact ⟨Nat.le_of_ble_eq_true hf, Nat.le_of_ble_eq_true hn,
    Nat.eq_of_beq_eq_true hg, Nat.eq_of_beq_eq_true ha⟩

private theorem active_family {n : ℕ} (hn : n ≤ 32) (z : ℕ) :
    o128 % 2 ^ (128 * n) * z = pack 128 32 (fun r => if r < n then z else 0) := by
  rw [o128_pack, pack_cut hn _ (fun _ _ => by decide), ← pack_mul, ← pack_extend hn]
  simp only [one_mul]

private theorem guard_low {x : ℕ} (hx : x < 256) (h : x &&& 248 = 0) : x ≤ 7 := by
  have hs : x % 8 + x / 8 * 2 ^ 3 = x := by
    rw [mul_comm (x / 8)]
    exact Nat.mod_add_div x 8
  rw [← hs] at h
  change (x % 2 ^ 3 + x / 8 * 2 ^ 3) &&& (0 + 31 * 2 ^ 3) = 0 at h
  rw [land_lane 3 (x % 2 ^ 3) (x / 8) 0 31 (Nat.mod_lt _ (by decide)) (by decide), Nat.and_zero,
    zero_add,
    show (31 : ℕ) = 2 ^ 5 - 1 by rfl,
    Nat.and_two_pow_sub_one_of_lt_two_pow (by omega : x / 8 < 2 ^ 5)] at h
  change x / 8 * 8 = 0 at h
  omega

private theorem row_guard {f x : ℕ} (hf : f < 32) (hx : x < 2 ^ 128)
    (h : x &&& 0xfffff8f8f8f8f8f8f8f8f8f8f8f8f8f8 = f * 2 ^ 112) :
    x = pack 8 14 (digit 8 x) + f * 2 ^ 112 ∧ ∀ i < 14, digit 8 x i ≤ 7 := by
  rw [guard_eq, family_pack] at h
  have hd (i : ℕ) (hi : i < 16) : digit 8 x i &&& relGuard i = relFamily f i := by
    have he := congrArg (fun w => digit 8 w i) h
    rw [digit_and, digit_pack (fun j _ => by unfold relGuard; split <;> decide) hi,
      digit_pack (fun j _ => by unfold relFamily; split <;> omega) hi] at he
    exact he
  have hhi (i : ℕ) (hi : i < 16) (hlo : 14 ≤ i) : digit 8 x i = relFamily f i := by
    have he := hd i hi
    rw [relGuard, ite_eq_right (by omega), show (255 : ℕ) = 2 ^ 8 - 1 by rfl,
      Nat.and_two_pow_sub_one_of_lt_two_pow (digit_lt 8 x i)] at he
    exact he
  refine ⟨?_, fun i hi => guard_low (digit_lt 8 x i) ?_⟩
  · calc
      x = pack 8 16 (digit 8 x) := by rw [pack_digit, Nat.mod_eq_of_lt hx]
      _ = pack 8 16 (fun i => if i < 14 then digit 8 x i else relFamily f i) := by
        apply pack_congr
        intro i hi
        by_cases hlo : i < 14
        · rw [ite_eq_left hlo]
        · rw [ite_eq_right hlo, hhi i hi (by omega)]
      _ = _ := join_family f _
  · simpa only [relGuard, relFamily, ite_eq_left hi, ite_eq_right (by omega : i ≠ 14)]
      using hd i (by omega)

/-- Bounds the exponents and family fields of the rows accepted by the packed relation test. -/
theorem relBounds {s f n u : ℕ} (hu : u < 2 ^ (128 * n)) (h : relU (notS s) f n u = true) :
    n ≤ 32 ∧ f < 32 ∧ ∀ r < n,
      uRow u r = pack 8 14 (digit 8 (uRow u r)) + f * 2 ^ 112 ∧
      ∀ i < 14, digit 8 (uRow u r) i ≤ 7 ∧
        (s.testBit i = false → digit 8 (uRow u r) i ≤ 5) := by
  obtain ⟨hf, hn, hg, ha⟩ := relU_tests h
  let x := digit 128 u
  have hf' : f < 32 := by omega
  have hx : u = pack 128 32 x := pack_covered hn hu
  rw [repeated128, active_family hn] at hg
  have hguard (r : ℕ) (hr : r < n) :
      x r = pack 8 14 (digit 8 (x r)) + f * 2 ^ 112 ∧ ∀ i < 14, digit 8 (x r) i ≤ 7 := by
    have he := congrArg (fun w => digit 128 w r) hg
    have hfword : f * 2 ^ 112 < 2 ^ 128 :=
      (Nat.mul_lt_mul_of_pos_right hf' (by positivity : 0 < (2 : ℕ) ^ 112)).trans_le
        (by decide +kernel)
    rw [digit_and, digit_pack (fun _ _ => by decide) (hr.trans_le hn),
      digit_pack (fun j _ => by split <;> first | exact hfword | positivity) (hr.trans_le hn),
      ite_eq_left hr] at he
    exact row_guard hf' (digit_lt 128 u r) he
  have hall (r : ℕ) :
      ∃ z ≤ f, x r = pack 8 14 (digit 8 (x r)) + z * 2 ^ 112 ∧
        ∀ i < 14, digit 8 (x r) i ≤ 7 := by
    by_cases hr : r < n
    · exact ⟨f, le_rfl, hguard r hr⟩
    · have hz : x r = 0 := by
        have ht := hu.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 128
        (show n ≤ r by omega)))
        simp only [x, digit, Nat.div_eq_of_lt ht, Nat.zero_mod]
      have hzero : digit 8 0 = fun _ => 0 := by
        funext i
        simp only [digit, Nat.zero_div, Nat.zero_mod]
      refine ⟨0, Nat.zero_le _, ?_⟩
      simp only [hz, hzero, pack_zero, zero_mul, add_zero, true_and, Nat.zero_le, implies_true]
  have bias (k : ℕ) : k * notS s = pack 8 14 (outsideByte s k) := by
    rw [mul_comm, notS_mul]
  have hbyte (r i : ℕ) (hi : i < 14) : digit 8 (x r) i + outsideByte s 2 i < 2 ^ 8 := by
    obtain ⟨_, _, _, hd⟩ := hall r
    have := hd i hi
    unfold outsideByte
    split <;> omega
  have hadd (r : ℕ) :
      x r + 2 * notS s < 2 ^ 128 ∧ ∀ i < 14,
        digit 8 (x r + 2 * notS s) i = digit 8 (x r) i + outsideByte s 2 i := by
    obtain ⟨z, hz, he, _⟩ := hall r
    let a := fun i => digit 8 (x r) i + outsideByte s 2 i
    have hsum : x r + 2 * notS s = pack 8 16 (fun i => if i < 14 then a i else relFamily z i) := by
      rw [join_family, he, bias, add_right_comm, pack_add]
    have hb (i : ℕ) (_ : i < 16) : (if i < 14 then a i else relFamily z i) < 2 ^ 8 := by
      split
      · exact hbyte r i (by assumption)
      · unfold relFamily
        split <;> omega
    refine ⟨hsum ▸ pack_lt hb, fun i hi => ?_⟩
    rw [hsum, digit_pack hb (by omega : i < 16), ite_eq_left hi]
  have hm (i : ℕ) (_ : i < 14) : outsideByte s 8 i < 2 ^ 8 := by
    unfold outsideByte
    split <;> decide
  rw [repeated128, repeated128, hx, ← pack_add] at ha
  refine ⟨hn, hf', fun r hr => ⟨(hguard r hr).1, fun i hi => ⟨(hguard r hr).2 i hi, ?_⟩⟩⟩
  intro hs
  have hr' := hr.trans_le hn
  have hrow := congrArg (fun w => digit 128 w r) ha
  rw [digit_and, digit_pack (fun j _ => (hadd j).1) hr',
    digit_pack (fun _ _ => (bias 8).symm ▸ (pack_lt hm).trans_le
      (Nat.pow_le_pow_right (by decide) (by decide : 8 * 14 ≤ 128))) hr'] at hrow
  simp only [digit, Nat.zero_div, Nat.zero_mod] at hrow
  change (x r + 2 * notS s) &&& (8 * notS s) = 0 at hrow
  rw [bias 8] at hrow
  have hbit := congrArg (fun w => digit 8 w i) hrow
  rw [digit_and, digit_pack hm hi, (hadd r).2 i hi] at hbit
  simp only [outsideByte, hs, Bool.false_eq_true, ite_false, digit, Nat.zero_div,
    Nat.zero_mod] at hbit
  have hb := (hguard r hr).2 i hi
  change (digit 8 (x r) i + 2) &&& 8 = 0 at hbit
  change digit 8 (x r) i ≤ 5
  generalize digit 8 (x r) i = d at hbit hb ⊢
  interval_cases d <;> revert hbit <;> decide
