/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.@@NS@@.JointAtOne.Above
public import QED.FourLoop.GroupV.@@NS@@.JointAtOne.Below
public import QED.FourLoop.GroupV.@@NS@@.RowAbove.ChangeTest0
public import QED.FourLoop.GroupV.@@NS@@.RowBelow.ChangeTest0

/-!
# The joint of the two rows of @@NAME@@ at `t = 1`

At `t = 1` both rows have singular terms. `joint` says that the row below one goes over into the
row above one: the jump of the product of the row with the functions of the path is not larger than
`errorBound`.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.@@NS@@.JointAtOne

open Finset Polynomial
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

noncomputable section

/-- The equation of the joint for the finite parts of the two rows. -/
theorem exists_joint_equation (i : Fin @@NF@@) :
    ∃ w : ℚ[X],
        ∑ j : Fin RowBelow.functions.N, termsBelowData.finitePart j * RowBelow.functions.S j i -
        ∑ j : Fin RowAbove.functions.N, termsAboveData.finitePart j * RowAbove.functions.S j i =
      (X - 1) * (derivative (numbers.solution solutionDenominator i *
          (pathLead i).map (Int.castRingHom ℚ)) +
        ∑ l : Fin @@NF@@, numbers.solution solutionDenominator l *
          (pathCoefficient l i).map (Int.castRingHom ℚ)) -
        ((@@K@@ : ℕ) : ℚ[X]) * (numbers.solution solutionDenominator i *
          (pathLead i).map (Int.castRingHom ℚ)) +
        (∑ k ∈ range (@@K@@ + 1), C (remainder i k) * (X - 1) ^ k + (X - 1) ^ (@@K@@ + 1) * w) := by
  have h := RowBelow.change_test
  have h' := RowAbove.change_test
  simp only [ChangeData.globalTest, Bool.and_eq_true] at h h'
  obtain ⟨w, hw⟩ := exists_equation (P := termsBelowData.finitePart)
    (P' := termsAboveData.finitePart) (fun _ => hasTaylorBelow) (fun _ => hasTaylorAbove)
    h.2.1.1 h.2.1.2 h'.2.1.1 h'.2.1.2 i
  refine ⟨w, Eq.trans ?_ hw⟩
  refine congrArg₂ _ ?_ ?_ <;> rfl

/-- **The joint of the two rows at `t = 1`.** -/
def joint : JointAtOneData pathLead pathCoefficient RowBelow.functions RowAbove.functions @@k@@
    (fun t i => fnT (pathFunction i) t) errorBound where
  K := @@K@@
  left := termsBelowData
  right := termsAboveData
  y i := numbers.solution solutionDenominator i
  d := remainder
  w i := (exists_joint_equation i).choose
  eq i := (exists_joint_equation i).choose_spec
  β i _ := valueBound i
  bound i k _ := abs_tcoef_le i k
  err := sum_abs_remainder_mul_le

end

end QED.FourLoop.GroupV.@@NS@@.JointAtOne
