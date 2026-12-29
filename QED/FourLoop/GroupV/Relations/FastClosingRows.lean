/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.ClosingRowBounds

/-!
# Fast Closing Rows

Shows that the packed closing-row test gives valid rows with the specified labels.
-/

@[expose] public section

open Finset QED.DimReg.GaussCert QED.Algebra.CompactCert
namespace QED.FourLoop.GroupV.Relations

open RelationRowProof

namespace RowProof

/-- The row `r` of a number below `2 ^ (128 * n)` is zero for `r >= n`. -/
theorem row_zero {n u r : ℕ} (hu : u < 2 ^ (128 * n)) (hr : n ≤ r) :
    uRow u r = 0 := by
  have hh := hu.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 128 hr))
  simp only [uRow, Nat.div_eq_of_lt hh, Nat.zero_mod]

/-- The labels of a chunk that passes the test are the packing of the rows of `u`, shifted by 16
bits. -/
theorem pack_shifted_rows {S : StC} (hS : S.ok = true) {u : ℕ} (hu : u < 2 ^ 4096) :
    S.x u = pack (192 * S.st) 32 (fun r => uRow u r * 2 ^ 16) := by
  rw [StC.x_eq hS hu, pack]
  simp only [pow_add, mul_assoc, mul_comm (2 ^ 16)]

private theorem mask_row {x : ℕ} (hx : x < 2 ^ 117) :
    (x * 2 ^ 16) &&& 0x1fffffffffffffffffffffffffffff0000 = x * 2 ^ 16 := by
  conv_lhs => rw [← zero_add (x * 2 ^ 16)]
  change (0 + x * 2 ^ 16) &&& (0 + (2 ^ 117 - 1) * 2 ^ 16) = _
  rw [land_lane _ _ _ _ _ (by decide) (by decide), Nat.zero_and, zero_add,
    Nat.and_two_pow_sub_one_of_lt_two_pow hx]

private theorem close_packed {S : StC} {c n u : ℕ} {v : VR} (hS : S.ok = true)
    (hn : n ≤ 32) (hu : u < 2 ^ (128 * n)) (hc : c < NC)
    (hrow : ∀ r < n, uRow u r < 2 ^ 117) :
    (closeD S c n u v).U = pack (192 * S.st) n
      (fun r => uRow u r * 2 ^ 16 + (32 * c + r) * 2 ^ 146) := by
  let Y := 192 * S.st
  have hok := hS
  simp only [StC.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hok
  obtain ⟨hst, ho, hj, _⟩ := hok
  change S.o = ones Y 32 at ho
  change S.j = ((List.range 32).map fun r => r * 2 ^ (146 + Y * r)).sum at hj
  have hY : 384 ≤ Y := by dsimp [Y]; omega
  have hbits : 128 * n ≤ 4096 := Nat.mul_le_mul_left 128 hn
  have hlarge := hu.trans_le (Nat.pow_le_pow_right (n := 2) (by decide) hbits)
  have hb (r : ℕ) : uRow u r < 2 ^ 117 := by
    by_cases hr : r < n
    · exact hrow r hr
    · rw [row_zero hu (by omega)]
      positivity
  have hs (r : ℕ) : uRow u r * 2 ^ 16 < 2 ^ Y := by
    have h := Nat.mul_lt_mul_of_pos_right (hb r) (show 0 < (2 : ℕ) ^ 16 by positivity)
    rw [← pow_add] at h
    exact h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  let p : ℕ := 0x1fffffffffffffffffffffffffffff0000
  have hp : p < 2 ^ Y := (show p < 2 ^ 133 by decide +kernel).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hmask : S.x u &&& (S.o * p) = pack Y n (fun r => uRow u r * 2 ^ 16) := by
    rw [pack_shifted_rows hS hlarge, ho, ones_mul_pack (by omega : 0 < Y),
      land_pack _ _ _ _ (fun _ _ => hp)]
    calc
      _ = pack Y 32 (fun r => uRow u r * 2 ^ 16) := by
        apply pack_congr
        intro r hr
        rw [digit_pack (fun i _ => hs i) hr]
        exact mask_row (hb r)
      _ = pack Y n (fun r => uRow u r * 2 ^ 16) := by
        rw [← pack_extend hn]
        apply pack_congr
        intro r _
        by_cases hr : r < n
        · rw [ite_eq_left hr]
        · rw [ite_eq_right hr, row_zero hu (by omega), zero_mul]
  have hj' : S.j = pack Y 32 (fun r => r * 2 ^ 146) := by
    rw [hj, list_range_sum, pack]
    simp only [pow_add, mul_assoc]
  have hid (r : ℕ) (hr : r < 32) : (32 * c + r) * 2 ^ 146 < 2 ^ Y := by
    have hc' := hc
    rw [NC_eq] at hc'
    have h : 32 * c + r < 2 ^ 18 := by change 32 * c + r < 262144; omega
    have h' := Nat.mul_lt_mul_of_pos_right h (show 0 < (2 : ℕ) ^ 146 by positivity)
    rw [← pow_add] at h'
    exact h'.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hhead : (S.j + S.o * (c <<< 151)) % 2 ^ (Y * n) =
      pack Y n (fun r => (32 * c + r) * 2 ^ 146) := by
    rw [hj', ho, Nat.shiftLeft_eq,
      show c * 2 ^ 151 = 32 * c * 2 ^ 146 by
        rw [show (151 : ℕ) = 5 + 146 by rfl, pow_add, ← mul_assoc, mul_comm c]; rfl,
      ones_mul_pack (by omega : 0 < Y), ← pack_add]
    have h (k : ℕ) : pack Y k (fun i => i * 2 ^ 146 + 32 * c * 2 ^ 146) =
        pack Y k (fun i => (32 * c + i) * 2 ^ 146) := by
      apply pack_congr
      intro r _
      rw [add_mul, add_comm]
    rw [h, pack_cut hn _ (fun r hr => hid r (hr.trans_le hn))]
  change (S.x u &&& (S.o * p)) + (S.j + S.o * (c <<< 151)) % 2 ^ (Y * n) = _
  rw [hmask, hhead, pack_add]

private theorem labs_getD (n u r : ℕ) (hr : r < n) : (labsU n u).getD r 0 = uRow u r := by
  have h : r < (labsU n u).length := by simpa only [labsU, List.length_map, List.length_range]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  simp only [labsU, Option.getD_some, List.getElem_map, List.getElem_range]

end RowProof

/-- Uses the packed closing-row test to certify the decoded rows and their labels. -/
theorem closeU_ok {S : StC} (hS : S.ok = true) (h2 : S.st = 2) {fam : List ℕ} {c n u : ℕ} {v : VR}
    (hu : u < 2 ^ (128 * n)) (hc : c < NC) (h : closeU fam.length n u = true) :
    closeOk 11 fam c (closeD S c n u v) (labsU n u) = true := by
  obtain ⟨hn, hb⟩ := RowProof.closeBounds h hu
  have ho := hS
  simp only [StC.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at ho
  have hO : S.o = ones 384 32 := by rw [ho.2.1, h2]
  simp only [closeOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  refine ⟨?_, h2, ?_, ?_, ?_, hn, ?_, ?_⟩
  · change [Sg.I 1 S.o 0 0 0] = _
    rw [hO]
  · change (S.o * 0) % 2 ^ (192 * S.st * n) = 0
    rw [mul_zero, Nat.zero_mod]
  · change S.x u &&& (S.o * 0) = 0
    rw [mul_zero, Nat.and_zero]
  · simp only [labsU, List.length_map, List.length_range, closeD, datC]
  · rw [RowProof.close_packed hS hn hu hc (fun r hr => (hb r hr).1), list_range_sum, pack, h2]
    apply sum_congr rfl
    intro r hr
    rw [RowProof.labs_getD n u r (mem_range.mp hr)]
  · apply List.all_eq_true.mpr
    intro L hL
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hL
    obtain ⟨hr₁, hr₂, hr₃⟩ := hb r (List.mem_range.mp hr)
    simp only [labIn, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    refine ⟨hr₁, hr₂, List.all_eq_true.mpr ?_⟩
    intro i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact hr₃ i (List.mem_range.mp hi)

end QED.FourLoop.GroupV.Relations
