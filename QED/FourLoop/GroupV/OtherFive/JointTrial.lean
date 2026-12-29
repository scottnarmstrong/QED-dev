/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.Joint478
public import QED.FourLoop.GroupV.SetThree.Path.RowFactors
public import QED.FourLoop.GroupV.SetThree.Path.RowPowers
public import QED.FourLoop.GroupV.SetThree.Path.RowValues
import QED.FourLoop.GroupV.SetThree.Path.TablesFromRows

/-!
# The final statement with the 796 set 3 row values as in the trial

The set 3 products and the identities between their limits are supplied
by the existing proof. There is no independent premise for those tables.
-/

open QED.FourLoop.SetThree.Num (toFour)

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

/-- The exact premise of the set 3 trial, with its factors, powers and stored rows. -/
def Rows796 : Prop :=
  ∀ i < 796, Path.HasRowValue toFour SetThree.Path.Common.factors SetThree.Path.RowFactors.factors
    (SetThree.pathRow i) (SetThree.Path.rowPowers i) (SetThree.Path.RowValues.value i)

/-- The 796 row values already give the required tighter error for the 40 diagrams. -/
theorem three_of_rows (rows : Rows796) {x : ℝ} (h : IsSetThreeFamilyCoefficient x) :
    |x - (SetThree.setThreeNumber : ℝ)| ≤ 2 / 10 ^ 51 :=
  OtherFive.JointBudget.coefficient_near (SetThree.Path.tablesOfRows rows) h

/-- The published form, with the 478 diagrams entering only through their sum. -/
theorem groupV_of_rows_and_sum {v : ℚ} (rows : Rows796) (rest : |fiveLimits - v| ≤ 8 / 10 ^ 51) :
    (∃ A : ℝ, IsGroupVCoefficient A) ∧
      ∀ A : ℝ, IsGroupVCoefficient A → |A - (groupVNumber v : ℝ)| ≤ 1 / 10 ^ 50 :=
  groupV_of_sum (fun _ => three_of_rows rows) rest

/-- A row proof can instead supply one scalar bound by any method.
No differential matrix is assumed in this theorem. -/
theorem groupV_of_scalar {v : ℚ} {D : Family 857} {c : ℕ → ℕ → ℚ}
    (rows : Rows796) (reduced : Reduced D c)
    (h : ScalarBound D.value c v (8 / 10 ^ 51)) :
    (∃ A : ℝ, IsGroupVCoefficient A) ∧
      ∀ A : ℝ, IsGroupVCoefficient A → |A - (groupVNumber v : ℝ)| ≤ 1 / 10 ^ 50 :=
  groupV_of_rows_and_sum rows (by
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using reduced.near h)

/-- Certified data for the joint calculation supply that sum. -/
theorem groupV_of_rows {v : ℚ} (rows : Rows796) (rest : Data v (8 / 10 ^ 51)) :
    (∃ A : ℝ, IsGroupVCoefficient A) ∧
      ∀ A : ℝ, IsGroupVCoefficient A → |A - (groupVNumber v : ℝ)| ≤ 1 / 10 ^ 50 :=
  groupV_near (SetThree.Path.tablesOfRows rows) rest

end QED.FourLoop.GroupV.OtherFive
