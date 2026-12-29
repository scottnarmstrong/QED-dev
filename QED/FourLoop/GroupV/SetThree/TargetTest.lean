/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.TableA.Remaining
public import QED.FourLoop.GroupV.SetThree.TableB.Remaining
public import QED.FourLoop.GroupV.SetThree.TableC.Remaining
public import QED.FourLoop.GroupV.SetThree.TargetTables

/-!
# The final test of the tables of set 3

The exceptions of the three tables and the 123 final integrals cancel at each label and in each
order. Tables B and C enter with the factor `-1`. So the target of the set is the sum of table A, of
minus the tables B and C, and of the final integrals (`exists_tables_eq_target`). The coefficient of
the set uses this statement.
-/

@[expose] public section

open Finset
open QED.FourLoop.GroupV.RemainingRows

namespace QED.FourLoop.GroupV.SetThree

/-- **The exceptions of the tables and the final integrals cancel.** -/
theorem sumsVanish_setThree : sumsVanish (sortItems (exceptionItems (-1) TableA.remainingEntries
    TableA.remainingTargetRows (TableB.Remaining01.entries ++ []) (TableC.Remaining01.entries ++ [])
    ++ finalItems)) 0 (fun _ => 0) = true := by decide +kernel

/-- All tests of the remaining rows for set 3. -/
noncomputable def remainingTests : RemainingTests setThreeTarget finalItems (-1)
    TableA.Joined.tables TableB.Joined.tables TableC.Joined.tables
    TableA.Joined.totals TableB.Joined.totals TableC.Joined.totals where
  q := 170080
  hq := by decide +kernel
  ea := TableA.remainingEntries
  et := TableA.remainingTargetRows
  eb := TableB.Remaining01.entries ++ []
  ec := TableC.Remaining01.entries ++ []
  comparedA := TableA.remainingTables
  comparedB := TableB.remainingTables
  comparedC := TableC.remainingTables
  vanish := sumsVanish_setThree

/-- **The target of set 3 is table A, minus the tables B and C, plus the final integrals**, at each
label outside the vanishing sectors and in each order from `-12` to `4` in `d - 4`. -/
theorem exists_tables_eq_target :
    ∃ (a : Tab) (b c : WideTab), a.Good hostLabels ∧ (b.Good hostLabels ∧ c.Good hostLabels) ∧
      ∀ y, Relations.LabOk y → Relations.zeroLab y = false → ∀ k : ℕ, k < 17 →
        polynomialOrder (setThreeTarget.coefficientsOf y) ((k : ℤ) - 12) =
          1 * tableOrder a.Den (a.g y) ((k : ℤ) - 12) +
          -1 * (Relations.Wide.ordC b.Den (b.g y) ((k : ℤ) - 12) +
            Relations.Wide.ordC c.Den (c.g y) ((k : ℤ) - 12)) +
          ∑ i ∈ range 123, finalCoefficient i ((k : ℤ) - 12) *
            shellCoefficient (finalFunction i) y :=
  exists_setThreeTables TableA.checkedLists TableB.checkedLists TableC.checkedLists remainingTests

end QED.FourLoop.GroupV.SetThree
