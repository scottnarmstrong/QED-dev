/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.TableCheck
import Mathlib.Tactic.IntervalCases

/-!
# The tables of the program

What the program of `QED.FourLoop.LineTrace.Kernel` reads in its four tables.

* `gradeK_eq`: the number of factors;
* `ok_eq`: the condition of one operation, on a bit and on the number of factors;
* `grade_eq`: the condition on the number of factors alone;
* `parity_eq`: the parity of the number of factors on one side.
-/

@[expose] public section

open QED.FourLoop.TraceKernel (force)

namespace QED.FourLoop.LineTrace.Kernel

/-- The blade of a code is the code modulo `2048`. -/
theorem bl_eq (c : ℕ) : bl c = c % 2048 := Nat.and_two_pow_sub_one_eq_mod c 11

/-- The blade of a code is below `2048`. -/
theorem bl_lt (c : ℕ) : bl c < 2048 := by
  rw [bl_eq]
  exact Nat.mod_lt _ (by norm_num)

/-- A code and its blade have the same lowest eleven bits. -/
theorem testBit_bl (c : ℕ) {i : ℕ} (hi : i < 11) : (bl c).testBit i = c.testBit i := by
  rw [bl_eq, show 2048 = 2 ^ 11 from rfl, Nat.testBit_mod_two_pow]
  simp only [hi, decide_true, Bool.true_and]

/-- A code and its blade have the same number of letters. -/
theorem grade_bl (c : ℕ) : grade (bl c) = grade c := by
  rw [grade, grade, bits_congr fun j hj => testBit_bl c hj]

/-- A code and its blade pass the same number of letters at a place below `11`. -/
theorem pas_bl (s : Bool) (c : ℕ) {i : ℕ} (hi : i < 11) : pas s (bl c) i = pas s c i := by
  have h1 : low (bl c) i = low c i := List.filter_congr fun j hj =>
    testBit_bl c ((List.mem_range.mp hj).trans hi)
  have h2 : up (bl c) i = up c i := List.filter_congr fun j hj =>
    testBit_bl c (by have := List.mem_range'_1.mp hj; omega)
  rw [pas, pas, h1, h2]

/-- The bit `b` of the number `x`, as the program reads it. -/
theorem and_one_eq (x b : ℕ) : Nat.land (Nat.shiftRight x b) 1 = (x.testBit b).toNat := by
  have h : Nat.land (Nat.shiftRight x b) 1 = x / 2 ^ b % 2 := by
    rw [show Nat.shiftRight x b = x >>> b from rfl, Nat.shiftRight_eq_div_pow]
    exact Nat.and_one_is_mod _
  rw [h, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ b) with h | h <;> rw [h] <;> rfl

/-- `Bool.rec 0 1 b` is the number of the logical value `b`. -/
theorem rec_toNat (b : Bool) : (Bool.rec 0 1 b : ℕ) = b.toNat := by cases b <;> rfl

/-- Two logical values with the same numbers are equal. -/
theorem toNat_inj {a b : Bool} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- The number of factors. -/
theorem gradeK_eq (c : ℕ) : gradeK gradeList c = grade c := by
  have h := Nat.eq_of_beq_eq_true (blades_true list_check (bl c) (bl_lt c))
  rw [grade_bl] at h
  rw [← h, gradeK, gradeK, bl_eq (bl c), bl_eq c, Nat.mod_mod]

/-- The row `i + 11 * v` of the table of the bits contains the blade of `c` if and only if the bit
`i` of `c` is `v`. -/
private theorem bit_row {i v : ℕ} (hi : i < 11) (hv : v < 2) (c : ℕ) :
    (row bitTable (i + 11 * v)).testBit (bl c) = ((c.testBit i).toNat == v) := by
  have h := Nat.eq_of_beq_eq_true (blades_true (allB_true bit_check (i + 11 * v) (by omega)) (bl c)
    (bl_lt c))
  have h1 : (i + 11 * v) % 11 = i := by omega
  have h2 : (i + 11 * v) / 11 = v := by omega
  rw [and_one_eq, h1, h2, and_one_eq, testBit_bl c hi, rec_toNat] at h
  exact toNat_inj h

/-- For `g < 16` the row `g` of the table of the grades contains the blade of `c` if and only if `c`
has at most `g` factors. -/
private theorem grade_row {g : ℕ} (hg : g < 16) (c : ℕ) :
    (row gradeTable g).testBit (bl c) = Nat.ble (grade c) g := by
  have h := Nat.eq_of_beq_eq_true (blades_true (allB_true grade_check g hg) (bl c) (bl_lt c))
  rw [and_one_eq, rec_toNat, gradeK_eq, grade_bl] at h
  exact toNat_inj h

/-- The condition on the number of factors. -/
theorem grade_eq {g : ℕ} (hg : g < 16) (c : ℕ) :
    Nat.beq (Nat.land (Nat.shiftRight (row gradeTable g) (bl c)) 1) 1 = decide (grade c ≤ g) := by
  rw [and_one_eq, grade_row hg]
  by_cases h : grade c ≤ g
  · rw [decide_eq_true h, Nat.ble_eq_true_of_le h]
    rfl
  · rw [decide_eq_false h, Bool.eq_false_of_not_eq_true fun e => h (Nat.le_of_ble_eq_true e)]
    rfl

/-- The condition on a bit and on the number of factors. -/
theorem ok_eq {i v g : ℕ} (hi : i < 11) (hv : v < 2) (hg : g < 16) (c : ℕ) :
    Nat.beq (Nat.land (Nat.shiftRight (Nat.land (row gradeTable g) (row bitTable (i + 11 * v)))
      (bl c)) 1) 1 = decide ((c.testBit i).toNat = v ∧ grade c ≤ g) := by
  rw [and_one_eq, show Nat.land (row gradeTable g) (row bitTable (i + 11 * v)) =
    row gradeTable g &&& row bitTable (i + 11 * v) from rfl, Nat.testBit_and, grade_row hg,
    bit_row hi hv]
  by_cases h : grade c ≤ g
  · rw [Nat.ble_eq_true_of_le h, Bool.true_and]
    by_cases h' : (c.testBit i).toNat = v
    · rw [decide_eq_true ⟨h', h⟩, beq_iff_eq.mpr h']
      rfl
    · rw [decide_eq_false fun e => h' e.1, beq_eq_false_iff_ne.mpr h']
      rfl
  · rw [decide_eq_false fun e => h e.2,
      Bool.eq_false_of_not_eq_true fun e => h (Nat.le_of_ble_eq_true e), Bool.false_and]
    rfl

/-- The parity of the number of factors on one side. -/
theorem parity_eq {i s : ℕ} (hi : i < 11) (hs : s < 2) (c : ℕ) :
    Nat.land (Nat.shiftRight (row parityTable (i + 11 * s)) (bl c)) 1 = pas (s == 1) c i % 2 := by
  have h := blades_true (allB_true parity_check i hi) (bl c) (bl_lt c)
  rw [Bool.and_eq_true] at h
  have h1 := Nat.eq_of_beq_eq_true h.1
  have h2 := Nat.eq_of_beq_eq_true h.2
  rw [pas_bl _ c hi] at h1 h2
  interval_cases s
  · exact h1
  · exact h2

end QED.FourLoop.LineTrace.Kernel

end
