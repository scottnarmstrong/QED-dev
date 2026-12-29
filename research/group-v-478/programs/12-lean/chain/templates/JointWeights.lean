/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.@@NS@@.ValueBounds

/-!
# The error of the joint of the two rows of @@NAME@@ at `t = 1`

The finite parts of the two rows at `t = 1` differ by the adjoint operator of the equations of the
path and by a remainder (`JointAtOneData`). The remainder starts with the power @@K@@ of `t - 1`; its
coefficients of this power, `weights`, multiply the values of the functions of the path at `t = 1`.
A program has written them. `sum_abs_remainder_mul_le` says that the error is not larger than
`errorBound`, and `abs_tcoef_le` has the bounds of the values.
-/

@[expose] public section

set_option linter.style.longLine false

open Finset
open QED.FourLoop.Passage

namespace QED.FourLoop.GroupV.@@NS@@.JointAtOne

/-- The weights of the values at `t = 1`: the number of the function, the denominator, and the list
with the numerator as its only member. There is no weight for the other functions. -/
def weights : List (ℕ × ℕ × List ℤ) :=
  @@weights@@

/-- The bound of the error of the joint. -/
def errorBound : ℚ := @@joint_error@@

/-- The coefficients of the remainder: the weight of the function `i` for `k = @@K@@`, and zero for all
other `k`. -/
def remainder (i : Fin @@NF@@) (k : ℕ) : ℚ :=
  if k = @@K@@ then
    (weights.map fun e => if e.1 = (i : ℕ) then (e.2.2.getD 0 0 : ℚ) / e.2.1 else 0).sum
  else 0

/-- The sum of the weights times the bounds of the values. -/
private theorem weights_le : (weights.map fun e =>
    |(e.2.2.getD 0 0 : ℚ) / e.2.1| * fnBnd (pathFunctionList.getD e.1 0)).sum ≤ errorBound := by
  decide +kernel

/-- A sum over the functions with a weight, for each list of weights. -/
private theorem sum_abs_mul_le (w : List (ℕ × ℕ × List ℤ)) :
    ∑ i : Fin @@NF@@,
      |(w.map fun e => if e.1 = (i : ℕ) then (e.2.2.getD 0 0 : ℚ) / e.2.1 else 0).sum| *
        valueBound i ≤ (w.map fun e =>
        |(e.2.2.getD 0 0 : ℚ) / e.2.1| * fnBnd (pathFunctionList.getD e.1 0)).sum := by
  induction w with
  | nil => simp
  | cons e w ih =>
    simp only [List.map_cons, List.sum_cons]
    calc _ ≤ ∑ i : Fin @@NF@@, ((if e.1 = (i : ℕ) then
            |(e.2.2.getD 0 0 : ℚ) / e.2.1| * fnBnd (pathFunctionList.getD e.1 0) else 0) +
          |(w.map fun e => if e.1 = (i : ℕ) then (e.2.2.getD 0 0 : ℚ) / e.2.1 else 0).sum| *
            valueBound i) := by
          refine sum_le_sum fun i _ => ?_
          refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (valueBound_nonneg i)).trans ?_
          rw [add_mul]
          refine add_le_add_left (le_of_eq ?_) _
          split_ifs with h
          · rw [h]; rfl
          · simp
      _ ≤ _ := by
          rw [sum_add_distrib]
          refine add_le_add ?_ ih
          by_cases h : e.1 < @@NF@@
          · rw [sum_eq_single_of_mem (⟨e.1, h⟩ : Fin @@NF@@) (mem_univ _) fun i _ hi =>
              ite_eq_right fun h' => hi (Fin.ext h'.symm), ite_eq_left rfl]
          · rw [sum_eq_zero fun i _ => ite_eq_right fun h' => h (lt_of_eq_of_lt h' i.2)]
            positivity

/-- **The error of the joint.** -/
theorem sum_abs_remainder_mul_le :
    ∑ i, ∑ k ∈ range (@@K@@ + 1), |remainder i k| * valueBound i ≤ errorBound := by
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) ((sum_abs_mul_le _).trans weights_le)
  rw [sum_eq_single_of_mem @@K@@ (by decide) fun k _ hk => by
    rw [remainder, ite_eq_right hk, abs_zero, zero_mul], remainder, ite_eq_left rfl]

/-- **The bounds of the values** that the remainder multiplies. -/
theorem abs_tcoef_le (i : Fin @@NF@@) (k : ℕ) (h : remainder i k ≠ 0) :
    |tcoef 1 (@@K@@ - k) fun t => fnT (pathFunction i) t| ≤ valueBound i := by
  obtain rfl : k = @@K@@ := by
    by_contra h'
    exact h (ite_eq_right h')
  rw [Nat.sub_self, tcoef, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  exact abs_pathValue_one_le i

end QED.FourLoop.GroupV.@@NS@@.JointAtOne
