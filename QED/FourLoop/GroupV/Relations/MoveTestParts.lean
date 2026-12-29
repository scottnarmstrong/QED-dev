/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.FastRowTests
public import QED.FourLoop.GroupV.Relations.MoveSeeds

/-!
# Move Test Parts

Reads the conditions in the fast move test and relates packed numerator fields to counts.
-/

@[expose] public section

open Finset QED.DimReg.GaussCert QED.Algebra.CompactCert

namespace QED.FourLoop.GroupV.Relations.MoveTestProof

open MoveRowProof (pack pack_add pack_congr pack_lt pack_range digit_pack digit4)

/-- The packed input ends after its last active row. -/
noncomputable def movTBounded (M : Mv) (st f1 n : ℕ) (is : List ℕ) (u : ℕ) : Bool :=
  movT M st f1 n is u && decide (u < 2 ^ (128 * n))

/-- The packed list-length function gives the ordinary list length. -/
@[simp] theorem lenL_eq {α : Type} (l : List α) : lenL l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg Nat.succ ih

private theorem boolGate (b c : Bool) : Bool.rec false c b = (b && c) := by
  cases b <;> rfl

private theorem boolEither (b c : Bool) : Bool.rec c true b = (b || c) := by
  cases b <;> rfl

/-- Extracts the individual conditions required by the bounded move test. -/
theorem checks {M : Mv} {st f1 n : ℕ} {is : List ℕ} {u : ℕ}
    (h : movT M st f1 n is u = true) :
    let on := o128 % 2 ^ (128 * n)
    let E := expT M.fs is
    n ≤ 32 ∧ f1 < 32 ∧ is.length ≤ 6 ∧ isT M.l1 is = true ∧ E.length ≤ 1000 ∧
    (E.length + 1 ≤ st ∨ 20 ≤ st) ∧ (lorL E &&& 0xffff0000ffff0000) = 0 ∧
    (u &&& (o128 * (0xffffffffffffffffffffffffffffffff - M.l1 * 15))) =
      on * ((0x0101010101010101010101010101 - M.l1) * 6 - isB is + (f1 <<< 112)) ∧
    ((u + on * (M.l1 * (16 - is.length))) &&& (o128 * (M.l1 * 16))) =
      on * (M.l1 * 16) := by
  simp only [movT, boolGate, boolEither, lenL_eq, Bool.and_eq_true, Bool.or_eq_true,
    Nat.ble_eq, Nat.beq_eq, and_assoc, show ∀ a : ℕ, a ≤ 31 ↔ a < 32 from fun a => by omega] at h
  exact h

/-- If `isT` passes, then all numerator indices are below `14` and none of them is a line. -/
theorem isT_spec {l1 : ℕ} {is : List ℕ} (h : isT l1 is = true) :
    ∀ a ∈ is, a < 14 ∧ (l1 >>> (8 * a) &&& 1) = 0 := by
  induction is with
  | nil => simp
  | cons a is ih =>
    have hb : (Nat.ble a 13 && (Nat.beq (l1 >>> (8 * a) &&& 1) 0 && isT l1 is)) = true := by
      simp only [isT, boolGate] at h
      exact h
    rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hb
    intro b hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact ⟨by omega, hb.2.1⟩
    · exact ih hb.2.2 _ hmem

/-- Tests whether an index labels a line in the momentum change. -/
def line (m : Chg) (i : ℕ) : Bool := (m.ls.map Prod.fst).contains i

/-- Keeps a value on line indices and returns zero elsewhere. -/
def lm (m : Chg) (x i : ℕ) : ℕ := if line m i then x else 0

/-- Keeps a value away from the line indices and returns zero on them. -/
def nm (m : Chg) (x i : ℕ) : ℕ := if line m i then 0 else x

/-- Keeping a value only on the lines does not make it larger. -/
theorem lm_le (m : Chg) (x i : ℕ) : lm m x i ≤ x := by
  unfold lm
  split <;> omega

private theorem nm_le (m : Chg) (x i : ℕ) : nm m x i ≤ x := by
  unfold nm
  split <;> omega

/-- The bit `i` of the line mask is the test `line`. -/
theorem lsMask_line (m : Chg) (i : ℕ) : (lsMask m).testBit i = line m i := by
  rw [MoveRowProof.lsMask_bit, line]
  apply Bool.eq_iff_iff.mpr
  simp

/-- A checked move has the line word equal to the packing of ones at the lines. -/
theorem ok_l1 {M : Mv} {f0 : ℕ} (h : M.ok f0 = true) : M.l1 = pack 8 14 (lm M.m 1) := by
  simp only [Mv.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  have hh : M.l1 = ((List.range 14).map fun a =>
      if (M.m.ls.map Prod.fst).contains a then 256 ^ a else 0).sum := by tauto
  rw [hh, ← pack_range]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [show (256 : ℕ) = 2 ^ 8 by rfl, ← pow_mul]
  cases hi : line M.m a <;> simp only [lm, line] at * <;>
    simp only [hi, Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul]

private theorem pack_singleton_digit (W n a : ℕ) (ha : a < n) :
    pack W n (fun i => if i = a then 1 else 0) = 2 ^ (W * a) := by
  rw [pack, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · exact fun h => (h (mem_range.mpr ha)).elim

/-- The sum of the powers of the fields of a list of indices is the packing of the numbers of
occurrences. -/
theorem sum_powers_count (W n : ℕ) (l : List ℕ) (hl : ∀ i ∈ l, i < n) :
    (l.map (fun i => 2 ^ (W * i))).sum = pack W n l.count := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, List.count_nil, MoveRowProof.pack_zero]
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)),
      ← pack_singleton_digit W n a (hl a List.mem_cons_self), ← pack_add]
    apply pack_congr
    intro i _
    by_cases hi : i = a
    · subst i
      simp [Nat.add_comm]
    · have ha : a ≠ i := Ne.symm hi
      simp [hi, ha]

/-- The word `wOf` is the packing in fields of four bits of the numbers of occurrences. -/
theorem wOf_pack {is : List ℕ} (hi : ∀ i ∈ is, i < 14) :
    wOf is = pack 4 14 is.count := by
  have he (i : ℕ) : (16 : ℕ) ^ i = 2 ^ (4 * i) := by rw [pow_mul]; rfl
  simpa only [wOf, he] using sum_powers_count 4 14 is hi

/-- The word `isB` is the packing in bytes of the numbers of occurrences. -/
theorem isB_pack {is : List ℕ} (hi : ∀ i ∈ is, i < 14) :
    isB is = pack 8 14 is.count := by
  have he (l : List ℕ) : isB l = (l.map (fun i => 2 ^ (8 * i))).sum := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      change 256 ^ a + isB l = 2 ^ (8 * a) + _
      rw [ih, pow_mul]
      rfl
  exact (he is).trans (sum_powers_count 8 14 is hi)

/-- For at most six numerators the digit `i` of `wOf` is the number of occurrences of `i`. -/
theorem wOf_digit {is : List ℕ} (hi : ∀ i ∈ is, i < 14) (hl : is.length ≤ 6) (i : ℕ) :
    dgt (wOf is) i = is.count i := by
  rw [wOf_pack hi, ← digit4, digit_pack _ _ _ (fun i _ =>
    (List.count_le_length ..).trans_lt ((show _ ≤ 6 from hl).trans_lt (by decide)))]
  split
  · rfl
  · exact (List.count_eq_zero_of_not_mem (fun hm => ‹¬ i < 14› (hi i hm))).symm

/-- The numbers of occurrences in a list of indices below `n` add up to its length. -/
theorem sum_counts {l : List ℕ} {n : ℕ} (hl : ∀ i ∈ l, i < n) :
    (∑ i ∈ range n, l.count i) = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have he (i : ℕ) : (a :: l).count i = (if i = a then 1 else 0) + l.count i := by
      by_cases h : i = a
      · subst i
        simp [Nat.add_comm]
      · simp [h, Ne.symm h]
    simp only [he, sum_add_distrib, List.length_cons]
    rw [ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)), sum_ite_eq' _ _ _,
      ite_eq_left (mem_range.mpr (hl a List.mem_cons_self)), Nat.add_comm]

/-- For at most six numerators the digit sum of `wOf` is their number. -/
theorem digSum_wOf {is : List ℕ} (hi : ∀ i ∈ is, i < 14) (hl : is.length ≤ 6) :
    digSum 14 (wOf is) = is.length := by
  rw [digSum_eq, Fin.sum_univ_eq_sum_range]
  simp only [wOf_digit hi hl]
  exact sum_counts hi

/-- A numerator that passes the test `isT` is not a line of the change. -/
theorem is_not_line {M : Mv} {is : List ℕ} (h1 : M.l1 = pack 8 14 (lm M.m 1))
    (ht : isT M.l1 is = true) {i : ℕ} (hi : i ∈ is) : line M.m i = false := by
  obtain ⟨hi', hz⟩ := isT_spec ht i hi
  have hd := digit_pack 8 14 (lm M.m 1)
    (fun a _ => (lm_le _ _ _).trans_lt (by decide)) i
  by_contra! ha
  have hyes : line M.m i = true := by cases h : line M.m i <;> simp_all only
  rw [← h1, ite_eq_left hi', lm, ite_eq_left hyes, MoveRowProof.digit] at hd
  rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod _ 1] at hz
  omega

end QED.FourLoop.GroupV.Relations.MoveTestProof
