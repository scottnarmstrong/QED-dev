/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.FourLoop.GroupV.OtherFive.JointTrial
public import QED.FourLoop.GroupV.OtherFive.JointCosts
public import QED.FourLoop.GroupV.OtherFive.JointCrossing
public import QED.FourLoop.GroupV.OtherFive.JointLocal
public import QED.FourLoop.GroupV.OtherFive.JointGrid
public import QED.FourLoop.GroupV.OtherFive.JointAllowance
public import QED.FourLoop.GroupV.OtherFive.JointMoves
public import QED.FourLoop.GroupV.OtherFive.JointSquares
public import QED.FourLoop.GroupV.OtherFive.JointBasisEnds
public import QED.FourLoop.GroupV.OtherFive.JointBasisFlow
public import QED.FourLoop.GroupV.OtherFive.JointInventory
public import QED.FourLoop.GroupV.OtherFive.JointSeam
public import QED.FourLoop.GroupV.OtherFive.JointMatching
public import QED.FourLoop.GroupV.OtherFive.JointFar
import QED.FourLoop.GroupV.SetThree.Path.TablesFromRows

/-!
# The joint calculation of group V

The 796 rows are the premise of the separate theorem for set 3.
All the other sets use one target, one reduction, the specified
857 functions and one row with its two pieces joined at one.
The number `v` and the checked inputs are still to be supplied.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

/-- The shortest interface for a new transport method. The functions in this
inequality are exactly the generated list in closed order. -/
theorem groupV_of_joint_bound {v : ℚ} {c : ℕ → ℕ → ℚ}
    (rows : Rows796) (target : Basis.Target c)
    (h : ScalarBound Basis.G c v (8 / 10 ^ 51)) :
    (∃ A : ℝ, IsGroupVCoefficient A) ∧
      ∀ A : ℝ, IsGroupVCoefficient A → |A - (groupVNumber v : ℝ)| ≤ 1 / 10 ^ 50 :=
  groupV_of_rows_and_sum rows (by
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using target.near h)

/-- With a scalar row certificate there is no differential system premise. -/
theorem groupV_of_direct {v : ℚ} {c : ℕ → ℕ → ℚ}
    (rows : Rows796) (target : Basis.Target c)
    (row : Basis.DirectRow c v (8 / 10 ^ 51)) :
    (∃ A : ℝ, IsGroupVCoefficient A) ∧
      ∀ A : ℝ, IsGroupVCoefficient A → |A - (groupVNumber v : ℝ)| ≤ 1 / 10 ^ 50 :=
  groupV_of_joint_bound rows target row.data.scalar

/-- If the five extra weights are negligible, the tadpole weight alone gives
a rational centre. The factor is exactly `16 * 196608`. -/
theorem groupV_of_one_weight {c : ℕ → ℕ → ℚ} {y : ℕ → ℤ} {d : ℤ}
    (rows : Rows796) (target : Basis.Target c)
    (R : Rounded y d (10 ^ 64)) (hc : ∀ j : Fin 283, c j 0 = (y j : ℚ) / d)
    (F : Flow Basis.G) (first : F.L 0 = ∑ i, (R.w i : ℝ) * Basis.G 0 i)
    {w : Fin 857 → ℚ} (last : F.L F.N = ∑ i, (w i : ℝ) * Basis.constant i)
    (hw : ∀ i ∈ Basis.extra, |w i| ≤ 1 / 10 ^ 54)
    (cost : F.cost ≤ 993 / 1000 * (196608 * (8 / 10 ^ 51))) :
    (∃ A : ℝ, IsGroupVCoefficient A) ∧
      ∀ A : ℝ, IsGroupVCoefficient A →
        |A - (groupVNumber (w 0 / 3145728) : ℝ)| ≤ 1 / 10 ^ 50 := by
  apply groupV_of_direct rows target
  refine Basis.rowOfSmall R hc F first last hw ?_
  rw [show w 0 / 16 - 196608 * (w 0 / 3145728) = 0 by ring, abs_zero, add_zero]
  exact cost

/-- The remaining 478 diagrams as a single sum with the concrete endpoint bounds. -/
theorem other_five_near {v ε : ℚ} (rest : Basis.Input v ε) :
    (∃ a : ℝ, IsOtherFiveSetsCoefficient a) ∧
      ∀ a : ℝ, IsOtherFiveSetsCoefficient a → |a - v| ≤ ε :=
  rest.data.otherFiveSets

/-- **Group V to absolute error at most `10⁻⁵⁰`**, conditional on the set 3 rows
and the single certificate for the other five sets. -/
theorem groupV_coefficient_near {v : ℚ} (rows : Rows796) (rest : Basis.Input v (8 / 10 ^ 51)) :
    (∃ A : ℝ, IsGroupVCoefficient A) ∧
      ∀ A : ℝ, IsGroupVCoefficient A → |A - (groupVNumber v : ℝ)| ≤ 1 / 10 ^ 50 :=
  groupV_of_rows rows rest.data

/-- If a shorter decimal is desired, this charges its rounding to the same error budget. -/
theorem groupV_coefficient_rounded {v ε result : ℚ} (rows : Rows796) (rest : Basis.Input v ε)
    (rounding : 2 / 10 ^ 51 + ε + |groupVNumber v - result| ≤ 1 / 10 ^ 50) :
    (∃ A : ℝ, IsGroupVCoefficient A) ∧
      ∀ A : ℝ, IsGroupVCoefficient A → |A - result| ≤ 1 / 10 ^ 50 :=
  groupV_rounded (SetThree.Path.tablesOfRows rows) rest.data rounding

end QED.FourLoop.GroupV.OtherFive
