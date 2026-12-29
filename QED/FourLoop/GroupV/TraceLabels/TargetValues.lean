/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedTargetRow
public import QED.FourLoop.GroupV.TargetCoefficients
public import QED.FourLoop.LineTrace.SumValue

/-! # The record of a stored row: its key, its polynomial and its value -/

@[expose] public section

open Finset Polynomial QED.FourLoop.LineTrace.Packed
open QED.FourLoop.GroupV.Relations.MoveRowProof
open QED.FourLoop.LineTrace (listAt lab digitAt polyAt polyAt_nil polyAt_cons)
open QED.FourLoop.GroupV.TargetRows (rowNumbers labelledCoefficients label coefficients coefficient)
namespace QED.FourLoop.LineTrace.PackedSound
attribute [local irreducible] PackedTest.w PackedTest.V PackedTest.K PackedTest.E PackedTest.bd

/-! ### The key -/
/-- The key with the fields `g`. -/
def keyOf (g : ℕ → ℕ) : ℕ := ∑ j ∈ range 14, g j * 2 ^ PackedTest.Lab.pos j
theorem keyOf_split (g : ℕ → ℕ) : keyOf g * 2 ^ PackedTest.V =
    (∑ j ∈ range 8, g j * 2 ^ (PackedTest.V + 5 * j)) + ∑ j ∈ range 6, g (8 + j) *
        2 ^ (PackedTest.V + PackedTest.E + 5 * j) := by
  rw [keyOf, show 14 = 8 + 6 from rfl, sum_range_add, add_mul, sum_mul, sum_mul]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    rw [PackedTest.Lab.pos, ite_eq_left (mem_range.mp hj), mul_assoc, ← pow_add, add_comm (5 * j)]
  · refine sum_congr rfl fun j _ => ?_
    rw [PackedTest.Lab.pos, ite_eq_right (by omega), mul_assoc, ← pow_add, E43]
    congr 2; ring
/-- The digit `j` of a row. -/
def dg (r j : ℕ) : ℕ := r / 16 ^ j % 16
theorem dg_le (r j : ℕ) : dg r j ≤ 15 := Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
theorem rawKey_eq (r : ℕ) : rawKey r = keyOf (dg r) * 2 ^ PackedTest.V := by
  rw [keyOf_split, rawKey]
  refine congrArg₂ (· + ·) (sum_congr rfl fun j _ => ?_) (sum_congr rfl fun j _ => ?_)
  · rw [dg, zero_add, pow_mul, show (2 : ℕ) ^ 4 = 16 from rfl]
  · rw [dg, show 32 + 4 * j = 4 * (8 + j) by ring, pow_mul, show (2 : ℕ) ^ 4 = 16 from rfl]
theorem allKey_eq : allKey = keyOf (fun _ => 15) * 2 ^ PackedTest.V := by rw [keyOf_split, allKey]
theorem keyOf_sub (r : ℕ) : allKey - rawKey r = keyOf (fun j => 15 - dg r j) * 2 ^ PackedTest.V :=
    by
  refine Nat.sub_eq_of_eq_add ?_
  rw [rawKey_eq, allKey_eq, ← add_mul, keyOf, keyOf, keyOf, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun j _ => by rw [← add_mul, Nat.sub_add_cancel (dg_le r j)]

/-- A number with fields of 5 bits, from a place on. -/
theorem fld (a b c i : ℕ) (hb : b < 32) (ha : a < 2 ^ i) : (a + b * 2 ^ i + c * 2 ^ (i + 5)) / 2 ^ i
    % 32 = b := by
  have h : a + b * 2 ^ i + c * 2 ^ (i + 5) = a + (b + c * 32) * 2 ^ i := by rw [pow_add]; ring
  rw [h, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt ha, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
theorem part_lt {g : ℕ → ℕ} (hg : ∀ j, g j < 16) (n : ℕ) (hn : n ≤ 14) : ∑ j ∈ range n, g j *
    2 ^ PackedTest.Lab.pos j < 2 ^ PackedTest.Lab.pos n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    rw [sum_range_succ]
    have h1 := ih (by omega)
    have h2 := Nat.pow_le_pow_right two_pos (pos_step n)
    have h3 : g n * 2 ^ PackedTest.Lab.pos n ≤ 15 * 2 ^ PackedTest.Lab.pos n :=
        Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (hg n))
    rw [pow_add] at h2
    omega
theorem rest_eq (g : ℕ → ℕ) (n m : ℕ) (hn : n + m ≤ 14) : ∃ c, ∑ j ∈ range m, g (n + j) *
    2 ^ PackedTest.Lab.pos (n + j) = c * 2 ^ PackedTest.Lab.pos n := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih (by omega)
    have h : ∀ n < 15, ∀ m < 15, PackedTest.Lab.pos n ≤ PackedTest.Lab.pos (n + m) := by
      decide +kernel
    refine ⟨c + g (n + m) * 2 ^ (PackedTest.Lab.pos (n + m) - PackedTest.Lab.pos n), ?_⟩
    rw [sum_range_succ, hc, add_mul, mul_assoc (g (n + m)), ← pow_add, Nat.sub_add_cancel
        (h n (by omega) m (by omega))]
theorem keyOf_fields {g : ℕ → ℕ} (hg : ∀ j, g j < 16) : (∀ i < 14, keyOf g / 2 ^ PackedTest.Lab.pos
    i % 32 = g i) ∧
    keyOf g / 2 ^ 40 % 8 = 0 := by
  constructor
  · intro i hi
    obtain ⟨c, hc⟩ := rest_eq g (i + 1) (13 - i) (by omega)
    have h1 : keyOf g = ∑ j ∈ range i, g j * 2 ^ PackedTest.Lab.pos j + g i *
        2 ^ PackedTest.Lab.pos i +
        c * 2 ^ (PackedTest.Lab.pos (i + 1) - PackedTest.Lab.pos i - 5) *
            2 ^ (PackedTest.Lab.pos i + 5) := by
      rw [keyOf, show 14 = i + 1 + (13 - i)
          by omega, sum_range_add, sum_range_succ, hc, mul_assoc c, ← pow_add]
      congr 3; have := pos_step i; omega
    rw [h1]
    exact fld _ _ _ _ ((hg i).trans (by norm_num)) (part_lt hg i hi.le)
  · obtain ⟨c, hc⟩ := rest_eq g 8 6 (by omega)
    have h1 : keyOf g = ∑ j ∈ range 8, g j * 2 ^ PackedTest.Lab.pos j + c * 8 * 2 ^ 40 := by
      rw [keyOf, show 14 = 8 + 6 from rfl, sum_range_add, hc, mul_assoc]; rfl
    have h2 : ∑ j ∈ range 8, g j * 2 ^ PackedTest.Lab.pos j < 2 ^ 40 := by
      rw [sum_range_succ]
      have h3 := part_lt hg 7 (by omega)
      have h4 := hg 7
      change _ + g 7 * 2 ^ 35 < _
      change _ < 2 ^ 35 at h3
      omega
    rw [h1, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt h2, zero_add,
        Nat.mul_mod_left]

theorem low_keyOf {g : ℕ → ℕ} (hg : ∀ j, g j < 16) : Low (keyOf g) := by
  obtain ⟨h1, h2⟩ := keyOf_fields hg
  have h3 : ∀ b < 74, highs.testBit b = true → b = 42 ∨ ∃ i < 14, b = PackedTest.Lab.pos i + 4 := by
    decide +kernel
  have h4 : highs < 2 ^ 74 := by decide +kernel
  refine Nat.eq_of_testBit_eq fun b => ?_
  rw [Nat.testBit_land, Nat.zero_testBit]
  cases h5 : highs.testBit b with
  | false => exact Bool.and_false _
  | true =>
    rw [Bool.and_true]
    have hb : b < 74 := by
      by_contra hb
      rw [Nat.testBit_lt_two_pow (h4.trans_le (Nat.pow_le_pow_right two_pos (by omega)))] at h5
      exact Bool.false_ne_true h5
    rcases h3 b hb h5 with rfl | ⟨i, hi, rfl⟩
    · have h6 : (keyOf g / 2 ^ 40 % 2 ^ 3).testBit 2 = false := by
        rw [show (2 : ℕ) ^ 3 = 8 from rfl, h2]
        rfl
      rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow] at h6
      simpa using h6
    · have h6 : (keyOf g / 2 ^ PackedTest.Lab.pos i % 2 ^ 5).testBit 4 = false := by
        rw [show (2 : ℕ) ^ 5 = 32 from rfl, h1 i hi]; exact Nat.testBit_lt_two_pow (hg i)
      rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow] at h6
      simpa [add_comm] using h6

/-! ### The coefficients -/
/-- The coefficient `j` of a row, with `2 ^ 23` added. -/
def co (r j : ℕ) : ℕ := r / 2 ^ (72 + 24 * j) % 2 ^ 24
/-- The polynomial of a row. -/
noncomputable def poR (r : ℕ) : ℤ[X] := ∑ j ∈ range 7, C ((co r j : ℤ) - 2 ^ 23) * Polynomial.X ^ j
theorem coeff_poR (r i : ℕ) : (poR r).coeff i = if i < 7 then (co r i : ℤ) - 2 ^ 23 else 0 := by
  rw [poR, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq]
  simp only [mem_range]
theorem bdd_poR (r : ℕ) : Bdd (2 ^ 23) 6 (poR r) := by
  constructor
  · intro j hj; rw [coeff_poR, ite_eq_right (by omega)]
  · intro j
    rw [coeff_poR]
    split_ifs
    · have : co r j < 2 ^ 24 := Nat.mod_lt _ (by positivity)
      rw [abs_le]; push_cast; constructor <;> omega
    · rw [abs_zero]; positivity
/-- The first part of a lane that is there. -/
def valR (r : ℕ) : ℕ := (rawCo r + 1 * 2 ^ PackedTest.V - 1 * allCo) % 2 ^ PackedTest.V
theorem dec_valR (r : ℕ) : dec PackedTest.bd 7 (valR r) = poR r := by
  have h1 : PackedTest.V = PackedTest.bd * 7 := V_eq
  have hc : (allCo : ℕ) ≤ rawCo r + 1 * 2 ^ PackedTest.V := by
    rw [one_mul]
    exact allCo_le.trans (Nat.le_add_left _ _)
  refine Is.dec_eq (n := 6) bd_pos ?_ (bdd_poR r) (by rw [bd31]; norm_num)
  rw [valR, h1]
  refine Is.mod ?_
  rw [Is, one_mul, one_mul, Nat.cast_sub (by rw [← h1]; simpa using hc), Nat.cast_add,
      ZMod.natCast_self, add_zero, poR, eval_finsetSum]
  rw [rawCo, allCo, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib, Int.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, zero_add]
  rw [show r / 2 ^ (72 + 24 * j) % 2 ^ 24 = co r j from rfl]
  generalize co r j = c
  push_cast
  rw [pow_mul]; ring

theorem rowLane_zero : rowLane 0 = 0 := by
  simp [rowLane, is1, rawCo, rawKey]
theorem rowLane_eq {r : ℕ} (h : r ≠ 0) : rowLane r = keyOf (fun j => 15 - dg r j) *
    2 ^ PackedTest.V + valR r := by
  rw [rowLane, is1, ite_eq_right h, ← keyOf_sub, valR, one_mul, one_mul, one_mul, add_comm]
theorem rec1_row {r : ℕ} (h : r ≠ 0) : rec1 0 (rowLane r) = .single (keyOf fun j => 15 - dg r j)
    (poR r) := by
  have hv : valR r < 2 ^ PackedTest.V := Nat.mod_lt _ (by positivity)
  rw [rec1, rowLane_eq h, key_mk hv, pv, value_mk hv, dec_valR, add_zero]
theorem bdd_row (r : ℕ) : Bdd (2 ^ 23) 6 (pv (rowLane r)) := by
  by_cases h : r = 0
  · rw [h, rowLane_zero, pv_zero]; exact bdd_zero _ _
  · have hv : valR r < 2 ^ PackedTest.V := Nat.mod_lt _ (by positivity)
    rw [rowLane_eq h, pv, value_mk hv, dec_valR]; exact bdd_poR r
theorem rowLane_lt (r : ℕ) : rowLane r < 2 ^ PackedTest.w := by
  by_cases h : r = 0
  · rw [h, rowLane_zero]; positivity
  · rw [rowLane_eq h]
    refine mk_lt ?_ (Nat.mod_lt _ (by positivity))
    have h1 : keyOf (fun j => 15 - dg r j) ≤ keyOf fun _ => 15 := sum_le_sum fun j _ =>
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    exact h1.trans_lt (by rw [show PackedTest.K = 79 by unfold PackedTest.K; rfl]; decide +kernel)

/-! ### The value of a row -/
section Value
variable {K : Type*} [CommRing K] (x : K) (z : ℕ → Kˣ)
theorem dg_label (r : ℕ) {j : ℕ} (hj : j < 14) : digitAt (label r) j = dg r j := by
  have h : (2 : ℕ) ^ 64 = 16 ^ j * 16 * 16 ^ (15 - j) := by
    rw [show (2 : ℕ) ^ 64 = 16 ^ 16 by norm_num, ← pow_succ, ← pow_add]; congr 1; omega
  rw [digitAt, label, dg, h, mul_assoc, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
theorem poly_row (r : ℕ) : eval₂RingHom (Int.castRingHom K) x (poR r) = polyAt (coefficients r) x :=
    by
  have h (j : ℕ) : coefficient r j = (co r j : ℤ) - 2 ^ 23 := by
    rw [coefficient, Int.subNatNat_eq_coe, co]; push_cast; rfl
  simp only [coefficients, h, polyAt_cons, polyAt_nil, poR, sum_range_succ, sum_range_zero, map_add,
      map_mul, map_pow,
    coe_eval₂RingHom, eval₂_C, eval₂_X, map_zero, Int.coe_castRingHom]
  ring
theorem lab_row (r : ℕ) : ((exps z (keyOf fun j => 15 - dg r j))⁻¹ : Kˣ) =
    (∏ i ∈ range 14, z i ^ 9)⁻¹ * lab z (label r) := by
  have h0 (f : ℕ → Kˣ) (n : ℕ) : ((List.range n).map f).prod = ∏ i ∈ range n, f i := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih,
          prod_range_succ]; simp
  have hg : ∀ j, (fun j => 15 - dg r j) j < 16 := fun j => by
    have := dg_le r j
    change 15 - _ < 16
    omega
  rw [exps, lab, h0, ← prod_inv_distrib, ← prod_inv_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  rw [(keyOf_fields hg).1 i hi, dg_label r hi, ← zpow_natCast, ← zpow_natCast, ← zpow_neg,
      ← zpow_neg, ← zpow_add]
  congr 1
  have := dg_le r i
  push_cast [Nat.cast_sub this]; ring
/-- The value of the row `r`; a row `0` is not there. -/
noncomputable def rowVal (r : ℕ) : K := if r = 0 then 0 else polyAt (coefficients r) x *
    (lab z (label r) : K)
theorem rd_row (r : ℕ) : rd x z (rec1 0 (rowLane r)) = (((∏ i ∈ range 14, z i ^ 9)⁻¹ : Kˣ) : K) *
    rowVal x z r := by
  by_cases h : r = 0
  · rw [h, rowLane_zero, rec1_zero, rd, map_zero, rowVal, ite_eq_left rfl, mul_zero]
  · rw [rec1_row h, rd, Lf_single, poly_row, lab_row, rowVal, ite_eq_right h, Units.val_mul]; ring
end Value

end QED.FourLoop.LineTrace.PackedSound
