/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.Blade
import Mathlib.Tactic.IntervalCases

/-!
# Codes with six open indices

A code is `b + 2 ^ 11 * t`: the blade `b` and one digit below `16` of `t` for each of six indices.
The bits `0` to `4` of the blade are the generators, the bits `5` to `10` the indices. The digit
`0` of an index means that it has no tag, `i + 1` that it is the component of the generator `i`,
and `8 + r` that it is in the factor `δ` with the index `r`.

* `enc`: the code; `dig`: the digits; `enc_dig`: every small code;
* `testBit_add`, `testBit_sub`: a letter more or less;
* `Good`: the codes in which exactly the indices of a set are open.
-/

@[expose] public section

open Finset QED.FourLoop.TraceBlade

namespace QED.FourLoop.LineTrace

/-! ### One bit -/

/-- Adding `2 ^ i` to a number whose bit `i` is clear sets this bit and changes no other bit. -/
theorem testBit_add {b i : ℕ} (hb : b.testBit i = false) (j : ℕ) :
    (b + 2 ^ i).testBit j = if j = i then true else b.testBit j := by
  have h1 : b / 2 ^ i % 2 = 0 := by
    have := Nat.testBit_eq_decide_div_mod_eq (x := b) (i := i)
    rw [hb] at this
    have h := of_decide_eq_false this.symm
    omega
  have h2 : b / 2 ^ i = 2 * (b / 2 ^ (i + 1)) := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    omega
  have h3 : b = 2 ^ (i + 1) * (b / 2 ^ (i + 1)) + b % 2 ^ i := by
    have h := Nat.div_add_mod b (2 ^ i)
    rw [h2] at h
    rw [pow_succ, mul_assoc]
    exact h.symm
  have h4 : b % 2 ^ i < 2 ^ i := Nat.mod_lt _ (by positivity)
  generalize b / 2 ^ (i + 1) = q at h3
  generalize b % 2 ^ i = r at h3 h4
  subst h3
  have h5 : r < 2 ^ (i + 1) := h4.trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have h6 : 2 ^ i + r < 2 ^ (i + 1) := by rw [pow_succ]; omega
  rw [add_assoc, add_comm r, Nat.testBit_two_pow_mul_add _ h6, Nat.testBit_two_pow_mul_add _ h5]
  rcases lt_trichotomy j i with h | h | h
  · rw [ite_eq_left (by omega : j < i + 1), ite_eq_left (by omega : j < i + 1),
      ite_eq_right h.ne, Nat.testBit_two_pow_add_gt h]
  · subst h
    rw [ite_eq_left (by omega : j < j + 1), ite_eq_left rfl, Nat.testBit_two_pow_add_eq,
      Nat.testBit_lt_two_pow h4]
    rfl
  · rw [ite_eq_right (by omega : ¬j < i + 1), ite_eq_right (by omega : ¬j < i + 1),
      ite_eq_right h.ne']

/-- If the bit `i` of `b` is set then `2 ^ i` is at most `b`. -/
theorem two_pow_le {b i : ℕ} (hb : b.testBit i = true) : 2 ^ i ≤ b := Nat.ge_two_pow_of_testBit hb

/-- Subtracting `2 ^ i` from a number whose bit `i` is set clears this bit and changes no other
bit. -/
theorem testBit_sub {b i : ℕ} (hb : b.testBit i = true) (j : ℕ) :
    (b - 2 ^ i).testBit j = if j = i then false else b.testBit j := by
  have h1 : (b - 2 ^ i).testBit i = false := by
    have h := Nat.testBit_eq_decide_div_mod_eq (x := b) (i := i)
    rw [hb] at h
    have h := of_decide_eq_true h.symm
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
    have h2 := Nat.sub_mul_div_of_le b (2 ^ i) 1 (by simpa using two_pow_le hb)
    rw [mul_one] at h2
    rw [h2]
    omega
  have h2 := testBit_add h1 j
  rw [Nat.sub_add_cancel (two_pow_le hb)] at h2
  split_ifs at h2 ⊢ with h
  · rw [h, h1]
  · exact h2.symm

/-! ### Codes -/

/-- The code of a blade and six digits. -/
def enc (b : ℕ) (t : ℕ → ℕ) : ℕ := b + ∑ q ∈ range 6, t q * 2 ^ (11 + 4 * q)

/-- The digit of the index `q`. -/
def dig (q c : ℕ) : ℕ := c / 2 ^ (11 + 4 * q) % 16

/-- The code of a blade and six digits, written out: the blade plus `2 ^ 11` times the number with
these digits to the base `16`. -/
theorem enc_eq (b : ℕ) (t : ℕ → ℕ) : enc b t = b + 2 ^ 11 * (t 0 + 16 * t 1 + 256 * t 2 +
    4096 * t 3 + 65536 * t 4 + 1048576 * t 5) := by
  simp only [enc, sum_range_succ, range_zero, sum_empty]
  norm_num
  ring

/-- One digit more. -/
theorem enc_update {b : ℕ} {t : ℕ → ℕ} {q : ℕ} (hq : q < 6) (h0 : t q = 0) (x : ℕ) :
    enc b (Function.update t q x) = enc b t + x * 2 ^ (11 + 4 * q) := by
  rw [enc, enc, add_assoc, ← add_sum_erase _ _ (mem_range.mpr hq),
    ← add_sum_erase _ (fun q => t q * 2 ^ (11 + 4 * q)) (mem_range.mpr hq)]
  simp only [Function.update_self, h0, zero_mul, zero_add]
  rw [add_comm (x * _)]
  congr 2
  exact sum_congr rfl fun r hr => by rw [Function.update_of_ne (ne_of_mem_erase hr)]

section Enc

variable {b : ℕ} {t : ℕ → ℕ}

/-- For a blade below `2048` the lowest eleven bits of the code are the bits of the blade. -/
theorem testBit_enc (hb : b < 2048) {j : ℕ} (hj : j < 11) :
    (enc b t).testBit j = b.testBit j := by
  rw [enc_eq, add_comm, Nat.testBit_two_pow_mul_add _ (show b < 2 ^ 11 by omega), ite_eq_left hj]

/-- For a blade below `2048` and digits below `16`, the digit `q` of the code is `t q`. -/
theorem dig_enc (hb : b < 2048) (ht : ∀ q < 6, t q < 16) {q : ℕ} (hq : q < 6) :
    dig q (enc b t) = t q := by
  have h0 := ht 0 (by norm_num)
  have h1 := ht 1 (by norm_num)
  have h2 := ht 2 (by norm_num)
  have h3 := ht 3 (by norm_num)
  have h4 := ht 4 (by norm_num)
  have h5 := ht 5 (by norm_num)
  rw [enc_eq, dig]
  interval_cases q <;> norm_num <;> omega

/-- The letters of a code are the letters of its blade. -/
theorem bits_enc (hb : b < 2048) : bits (enc b t) = bits b :=
  bits_congr fun _ hj => testBit_enc hb hj

/-- A code of a blade below `2048` and digits below `16` is smaller than `2 ^ 35`. -/
theorem enc_lt (hb : b < 2048) (ht : ∀ q < 6, t q < 16) : enc b t < 2 ^ 35 := by
  have h0 := ht 0 (by norm_num)
  have h1 := ht 1 (by norm_num)
  have h2 := ht 2 (by norm_num)
  have h3 := ht 3 (by norm_num)
  have h4 := ht 4 (by norm_num)
  have h5 := ht 5 (by norm_num)
  rw [enc_eq]
  norm_num
  omega

end Enc

/-- The number of letters of a code is that of its blade. -/
theorem grade_enc {b : ℕ} (hb : b < 2048) (t : ℕ → ℕ) : grade (enc b t) = grade b := by
  rw [grade, grade, bits_enc hb]

/-- The number of letters passed from one side at a place below `11` is the same for a code and for
its blade. -/
theorem pas_enc {b : ℕ} (hb : b < 2048) (t : ℕ → ℕ) (side : Bool) {i : ℕ} (hi : i < 11) :
    pas side (enc b t) i = pas side b i := by
  have h1 : low (enc b t) i = low b i := List.filter_congr fun j hj =>
    testBit_enc hb ((List.mem_range.mp hj).trans hi)
  have h2 : up (enc b t) i = up b i := List.filter_congr fun j hj =>
    testBit_enc hb (by have := List.mem_range'_1.mp hj; omega)
  rw [pas, pas, h1, h2]

/-- Setting a clear bit below `11` raises the number of letters by one. -/
theorem grade_add {b i : ℕ} (hi : i < 11) (hb : b.testBit i = false) :
    grade (b + 2 ^ i) = grade b + 1 := by
  have h (j) (hj : j ≠ i) : (b + 2 ^ i).testBit j = b.testBit j := by
    rw [testBit_add hb, ite_eq_right hj]
  rw [grade, grade, bits_split _ hi, bits_split b hi, low_congr h, up_congr h, testBit_add hb,
    ite_eq_left rfl, hb]
  simp
  omega

/-- Clearing a set bit below `11` lowers the number of letters by one. -/
theorem grade_sub {b i : ℕ} (hi : i < 11) (hb : b.testBit i = true) :
    grade (b - 2 ^ i) + 1 = grade b := by
  have h := grade_add hi (b := b - 2 ^ i) (by rw [testBit_sub hb, ite_eq_left rfl])
  rwa [Nat.sub_add_cancel (two_pow_le hb), eq_comm] at h

/-- Setting a clear bit below `11` in a number below `2048` gives a number below `2048`. -/
theorem add_lt {b i : ℕ} (hi : i < 11) (h : b < 2048) (hb : b.testBit i = false) :
    b + 2 ^ i < 2048 := by
  refine Nat.lt_pow_two_of_testBit (n := 11) _ fun j hj => ?_
  rw [testBit_add hb, ite_eq_right (by omega)]
  exact Nat.testBit_lt_two_pow (h.trans_le
    (Nat.pow_le_pow_right two_pos hj : 2 ^ 11 ≤ 2 ^ j))

/-! ### Good codes -/

/-- The index `q` with the digits `t` and the bits `B`: an open index is a factor of the blade, or
it has a tag. An index that is not open does not occur. -/
def Slot (O : Finset ℕ) (t : ℕ → ℕ) (B : ℕ → Bool) (q : ℕ) : Prop :=
  (q ∉ O ∧ B q = false ∧ t q = 0) ∨ (q ∈ O ∧ B q = true ∧ t q = 0) ∨
    (q ∈ O ∧ B q = false ∧ 1 ≤ t q ∧ t q ≤ 5) ∨ (q ∈ O ∧ B q = false ∧
      8 ≤ t q ∧ t q < 14 ∧ t q - 8 ≠ q ∧ t q - 8 ∈ O ∧ t (t q - 8) = 8 + q)

/-- A blade and digits in which the indices of the set `O` are open. -/
structure Fits (O : Finset ℕ) (b : ℕ) (t : ℕ → ℕ) : Prop where
  lt : b < 2048
  slot : ∀ q < 6, Slot O t (fun q => b.testBit (5 + q)) q

/-- The codes in which exactly the indices of the set `O` are open. -/
def Good (O : Finset ℕ) (c : ℕ) : Prop := ∃ b t, Fits O b t ∧ c = enc b t

/-- The six digits of a blade with open indices are below `16`. -/
theorem Fits.dig_lt {O : Finset ℕ} {b : ℕ} {t : ℕ → ℕ} (h : Fits O b t) : ∀ q < 6, t q < 16 := by
  intro q hq
  rcases h.slot q hq with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h, _⟩ <;> omega

section Slots

variable {O : Finset ℕ} {t : ℕ → ℕ} {B B' : ℕ → Bool} (h : ∀ q < 6, Slot O t B q)
include h

/-- An index of the blade that gets the tag of a generator keeps the condition of every index. -/
private theorem slot_tag {q i : ℕ} (hq : q < 6) (hi : i < 5) (hb : B q = true)
    (h' : ∀ s, B' s = if s = q then false else B s) (s : ℕ) (hs : s < 6) :
    Slot O (Function.update t q (i + 1)) B' s := by
  have h1 := h q hq
  have h2 := h s hs
  have h3 := h' s
  clear h
  simp only [Slot, Function.update_apply] at *
  by_cases e : s = q <;> grind

/-- A new open index added as a factor of the blade keeps the condition of every index. -/
private theorem slot_open_bit {q : ℕ} (hq : q < 6) (h0 : q ∉ O)
    (h' : ∀ s, B' s = if s = q then true else B s) (s : ℕ) (hs : s < 6) :
    Slot (insert q O) t B' s := by
  have h1 := h q hq
  have h2 := h s hs
  have h3 := h' s
  clear h
  rw [Slot] at h1 h2 ⊢
  have h6 : t q = 0 := by grind
  by_cases e : s = q
  · subst e
    rw [ite_eq_left rfl] at h3
    simp_all
  · rw [ite_eq_right e] at h3
    rw [h3]
    rcases h2 with h2 | h2 | h2 | h2
    · simp_all
    · simp_all
    · simp_all
    · have e2 : t s - 8 ≠ q := fun e2 => by
        rw [e2, h6] at h2
        omega
      simp_all

/-- A new open index with the tag of a generator keeps the condition of every index. -/
private theorem slot_open_gen {q i : ℕ} (hq : q < 6) (hi : i < 5) (h0 : q ∉ O)
    (h' : ∀ s, B' s = B s) (s : ℕ) (hs : s < 6) :
    Slot (insert q O) (Function.update t q (i + 1)) B' s := by
  have h1 := h q hq
  have h2 := h s hs
  have h3 := h' s
  clear h
  simp only [Slot, Function.update_apply, mem_insert] at *
  by_cases e : s = q <;> grind

/-- A new open index that forms a pair with an index of the blade keeps the condition of every
index. -/
private theorem slot_open_pair {q r : ℕ} (hq : q < 6) (hr : r < 6) (h0 : q ∉ O) (hb : B r = true)
    (h' : ∀ s, B' s = if s = r then false else B s) (s : ℕ) (hs : s < 6) :
    Slot (insert q O) (Function.update (Function.update t q (8 + r)) r (8 + q)) B' s := by
  have h1 := h q hq
  have h2 := h s hs
  have h4 := h r hr
  have h3 := h' s
  clear h
  simp only [Slot, Function.update_apply, mem_insert] at *
  by_cases e : s = q <;> by_cases e' : s = r <;> grind

/-- Closing an index that is a factor of the blade keeps the condition of every index. -/
private theorem slot_close_bit {q : ℕ} (hq : q < 6) (hb : B q = true)
    (h' : ∀ s, B' s = if s = q then false else B s) (s : ℕ) (hs : s < 6) :
    Slot (O.erase q) t B' s := by
  have h1 := h q hq
  have h2 := h s hs
  have h3 := h' s
  clear h
  rw [Slot] at h1 h2 ⊢
  have h6 : t q = 0 := by grind
  by_cases e : s = q
  · subst e
    rw [ite_eq_left rfl] at h3
    simp_all
  · rw [ite_eq_right e] at h3
    rw [h3]
    rcases h2 with h2 | h2 | h2 | h2
    · simp_all
    · simp_all
    · simp_all
    · have e2 : t s - 8 ≠ q := fun e2 => by
        rw [e2, h6] at h2
        omega
      simp_all

/-- Closing an index that has the tag of a generator keeps the condition of every index. -/
private theorem slot_close_gen {q i : ℕ} (hq : q < 6) (hi : i < 5) (ht : t q = i + 1) (s : ℕ)
    (hs : s < 6) : Slot (O.erase q) (Function.update t q 0) B s := by
  have h1 := h q hq
  have h2 := h s hs
  clear h
  simp only [Slot, Function.update_apply, mem_erase] at *
  by_cases e : s = q <;> grind

/-- Closing two indices that form a pair keeps the condition of every index. -/
private theorem slot_close_pair {q r : ℕ} (hq : q < 6) (hr : r < 6) (ht : t q = 8 + r) (s : ℕ)
    (hs : s < 6) :
    Slot ((O.erase q).erase r) (Function.update (Function.update t q 0) r 0) B s := by
  have h1 := h q hq
  have h2 := h s hs
  have h4 := h r hr
  clear h
  simp only [Slot, Function.update_apply, mem_erase] at *
  by_cases e : s = q <;> by_cases e' : s = r <;> grind

end Slots

namespace Fits

variable {O : Finset ℕ} {b : ℕ} {t : ℕ → ℕ} (h : Fits O b t)
include h

/-- An index of the blade is open and has no tag. -/
theorem of_bit {q : ℕ} (hq : q < 6) (hb : b.testBit (5 + q) = true) : q ∈ O ∧ t q = 0 := by
  rcases h.slot q hq with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
  · exact absurd (hb.symm.trans h2) (by simp)
  · exact ⟨h1, h3⟩
  · exact absurd (hb.symm.trans h2) (by simp)
  · exact absurd (hb.symm.trans h2) (by simp)

/-- An index that is not open does not occur. -/
theorem of_notMem {q : ℕ} (hq : q < 6) (h0 : q ∉ O) : b.testBit (5 + q) = false ∧ t q = 0 := by
  rcases h.slot q hq with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact h2
  all_goals exact absurd h1 h0

/-- The three cases of an open index. -/
theorem cases {q : ℕ} (hq : q < 6) (h0 : q ∈ O) : (b.testBit (5 + q) = true ∧ t q = 0) ∨
    (b.testBit (5 + q) = false ∧ ((∃ i < 5, t q = i + 1) ∨
      ∃ r < 6, r ≠ q ∧ r ∈ O ∧ t q = 8 + r ∧ t r = 8 + q)) := by
  rcases h.slot q hq with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2, h3⟩ | ⟨_, h2, h3⟩
  · exact absurd h0 h1
  · exact .inl h2
  · exact .inr ⟨h2, .inl ⟨t q - 1, by omega, by omega⟩⟩
  · obtain ⟨h4, h5, h6, h7, h8⟩ := h3
    exact .inr ⟨h2, .inr ⟨t q - 8, by omega, h6, h7, by omega, h8⟩⟩

/-- A new generator in the blade. -/
theorem add_gen {i : ℕ} (hi : i < 5) (hb : b.testBit i = false) : Fits O (b + 2 ^ i) t := by
  refine ⟨add_lt (by omega) h.lt hb, ?_⟩
  have h2 : (fun q => (b + 2 ^ i).testBit (5 + q)) = fun q => b.testBit (5 + q) := by
    funext q
    rw [testBit_add hb, ite_eq_right (by omega)]
  rw [h2]
  exact h.slot

/-- A generator taken out of the blade. -/
theorem sub_gen {i : ℕ} (hi : i < 5) (hb : b.testBit i = true) : Fits O (b - 2 ^ i) t := by
  refine ⟨(Nat.sub_le _ _).trans_lt h.lt, ?_⟩
  have h2 : (fun q => (b - 2 ^ i).testBit (5 + q)) = fun q => b.testBit (5 + q) := by
    funext q
    rw [testBit_sub hb, ite_eq_right (by omega)]
  rw [h2]
  exact h.slot

omit h in
/-- Subtracting `2 ^ (5 + q)` from a blade that contains the index `q` removes exactly this index
from the bits of the indices. -/
theorem bits_sub {q : ℕ} (hb : b.testBit (5 + q) = true) (s : ℕ) :
    (b - 2 ^ (5 + q)).testBit (5 + s) = if s = q then false else b.testBit (5 + s) := by
  rw [testBit_sub hb]
  simp only [Nat.add_left_cancel_iff]

/-- An index of the blade gets the tag of a generator. -/
theorem tag {q i : ℕ} (hq : q < 6) (hi : i < 5) (hb : b.testBit (5 + q) = true) :
    Fits O (b - 2 ^ (5 + q)) (Function.update t q (i + 1)) :=
  ⟨(Nat.sub_le _ _).trans_lt h.lt, slot_tag h.slot hq hi hb (bits_sub hb)⟩

/-- A new open index in the blade. -/
theorem open_bit {q : ℕ} (hq : q < 6) (h0 : q ∉ O) : Fits (insert q O) (b + 2 ^ (5 + q)) t := by
  have h1 := (h.of_notMem hq h0).1
  exact ⟨add_lt (by omega) h.lt h1, slot_open_bit h.slot hq h0 fun s => by
    rw [testBit_add h1]
    simp only [Nat.add_left_cancel_iff]⟩

/-- A new open index with the tag of a generator, which is taken out of the blade. -/
theorem open_gen {q i : ℕ} (hq : q < 6) (hi : i < 5) (h0 : q ∉ O) (hb : b.testBit i = true) :
    Fits (insert q O) (b - 2 ^ i) (Function.update t q (i + 1)) :=
  ⟨(Nat.sub_le _ _).trans_lt h.lt, slot_open_gen h.slot hq hi h0 fun s => by
    rw [testBit_sub hb, ite_eq_right (by omega)]⟩

/-- A new open index that makes a pair with an index of the blade. -/
theorem open_pair {q r : ℕ} (hq : q < 6) (hr : r < 6) (h0 : q ∉ O)
    (hb : b.testBit (5 + r) = true) : Fits (insert q O) (b - 2 ^ (5 + r))
      (Function.update (Function.update t q (8 + r)) r (8 + q)) :=
  ⟨(Nat.sub_le _ _).trans_lt h.lt, slot_open_pair h.slot hq hr h0 hb (bits_sub hb)⟩

/-- An index of the blade is closed. -/
theorem close_bit {q : ℕ} (hq : q < 6) (hb : b.testBit (5 + q) = true) :
    Fits (O.erase q) (b - 2 ^ (5 + q)) t :=
  ⟨(Nat.sub_le _ _).trans_lt h.lt, slot_close_bit h.slot hq hb (bits_sub hb)⟩

/-- An index with the tag of a generator is closed. -/
theorem close_gen {q i : ℕ} (hq : q < 6) (hi : i < 5) (ht : t q = i + 1) :
    Fits (O.erase q) b (Function.update t q 0) := ⟨h.lt, slot_close_gen h.slot hq hi ht⟩

/-- An index with the tag of another index is closed. The other one does not occur any more. -/
theorem close_pair {q r : ℕ} (hq : q < 6) (hr : r < 6) (ht : t q = 8 + r) :
    Fits ((O.erase q).erase r) b (Function.update (Function.update t q 0) r 0) :=
  ⟨h.lt, slot_close_pair h.slot hq hr ht⟩

end Fits

end QED.FourLoop.LineTrace

end
