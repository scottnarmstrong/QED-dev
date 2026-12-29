/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.MeanTie
import Mathlib.Tactic.IntervalCases

/-!
# The zero sectors in the form of the test
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path

open QED.DimReg.GaussCert QED.Algebra.RatCert.Replay

/-- Extending the line mask appends one possible set bit. -/
private theorem outMask_succ (n m : ℕ) :
    outMask (n + 1) m = outMask n m |||
      (bif m.testBit n then 0 else 2 ^ (4 * n + 3)) := by
  let bit (a : ℕ) : ℕ := bif m.testBit a then 0 else 2 ^ (4 * a + 3)
  change ((List.range (n + 1)).map bit).foldr (· ||| ·) 0 =
    ((List.range n).map bit).foldr (· ||| ·) 0 ||| bit n
  rw [List.range_succ, List.map_append, List.foldr_append]
  simpa only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    Nat.or_zero, Nat.zero_or] using
    (List.foldr_assoc (op := fun x y : ℕ => x ||| y) (ha := ⟨Nat.or_assoc⟩)
      (l := (List.range n).map bit)
      (a₁ := 0) (a₂ := bit n))

/-- The line mask fits in its first `n` digits. -/
private theorem outMask_lt (n m : ℕ) : outMask n m < 2 ^ (4 * n) := by
  induction n with
  | zero => simp [outMask]
  | succ n ih =>
    rw [outMask_succ]
    apply Nat.or_lt_two_pow
    · exact ih.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    · cases m.testBit n with
      | false => exact Nat.pow_lt_pow_right (by decide) (by omega)
      | true => exact Nat.two_pow_pos _

/-- Each step of `outsideMask` inserts a bit exactly when the corresponding line is absent. -/
private theorem cmpl_digit (m i : ℕ) :
    (1 - ((m >>> i) &&& 1)) * (8 <<< (4 * i)) =
      (bif m.testBit i then 0 else 2 ^ (4 * i + 3)) := by
  have hs : (8 : ℕ) <<< (4 * i) = 2 ^ (4 * i + 3) := by
    rw [Nat.shiftLeft_eq, Nat.pow_add]
    exact Nat.mul_comm 8 _
  rw [hs, Nat.and_comm (m >>> i) 1, Nat.one_and_eq_mod_two]
  cases h : m.testBit i with
  | false =>
    have h0 : (m >>> i) % 2 = 0 := Nat.mod_two_eq_zero_iff_testBit_zero.mpr (by simpa using h)
    simp [h0]
  | true =>
    have h1 : (m >>> i) % 2 = 1 := Nat.mod_two_eq_one_iff_testBit_zero.mpr (by simpa using h)
    simp [h1]

/-- The line mask and the fixed numerator mask occupy disjoint digits. -/
private theorem cmpl_eq_masks (m : ℕ) : outsideMask m = outMask 11 m ||| 38421334321004544 := by
  let step (i s : ℕ) : ℕ := s + (1 - ((m >>> i) &&& 1)) * (8 <<< (4 * i))
  have hrec (n : ℕ) : Nat.rec 38421334321004544 step n = 38421334321004544 + outMask n m := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change step n (Nat.rec 38421334321004544 step n) = _
      rw [ih]
      dsimp only [step]
      rw [cmpl_digit, outMask_succ]
      cases m.testBit n with
      | false =>
        have hlt : outMask n m < 2 ^ (4 * n + 3) :=
          (outMask_lt n m).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Bool.cond_false, Nat.or_two_pow_eq_add_of_lt hlt, Nat.add_assoc]
      | true => simp
  change Nat.rec (motive := fun _ => ℕ) 38421334321004544 step 11 = _
  rw [hrec, Nat.or_comm]
  rw [show (38421334321004544 : ℕ) = 2 ^ 44 * 2184 by decide]
  exact Nat.two_pow_add_eq_or_of_lt (outMask_lt 11 m) 2184

/-- A label accepted by the replay's zero-sector test has value zero. -/
theorem zeroSectorSound : ZeroSectorSound := by
  intro k Z hZ d z hd h0 hz x hx hmem
  obtain ⟨hZh, hZm⟩ := Bool.and_eq_true_iff.mp hZ
  obtain ⟨y, hy, hym⟩ := List.any_eq_true.mp hZm
  have hhostZ : Z.h = (k : ℕ) := Nat.eq_of_beq_eq_true hZh
  have hmaskZ : y.1 = Z.m := Nat.eq_of_beq_eq_true hym
  change lazyAnd (Nat.beq (x >>> 56) Z.h)
    (Nat.beq ((x + 4803839602528529) &&& outsideMask Z.m) 0) = true at hmem
  rw [lazyAnd_eq, Bool.and_eq_true] at hmem
  have hhost : x / 16 ^ 14 = (k : ℕ) := by
    rw [show (16 : ℕ) ^ 14 = 2 ^ 56 by decide, ← Nat.shiftRight_eq_div_pow]
    exact (Nat.eq_of_beq_eq_true hmem.1).trans hhostZ
  have hmask : (x + upNum 14) &&& outsideMask Z.m = 0 := by
    rw [show upNum 14 = 4803839602528529 by decide]
    exact Nat.eq_of_beq_eq_true hmem.2
  rw [cmpl_eq_masks, Nat.and_or_distrib_left, Nat.or_eq_zero_iff, ← hmaskZ] at hmask
  refine zero_pack hd h0 hz k hy hhost hx ?_ hmask.1
  intro a ha hnum
  exact zero_mask hx hmask.2 ha (by interval_cases a <;> decide)

end QED.FourLoop.GroupV.Path

end
