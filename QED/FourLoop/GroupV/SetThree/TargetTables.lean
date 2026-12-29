/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.RemainingRows.TargetReduction
public import QED.FourLoop.GroupV.SetThree.FinalItems
public import QED.FourLoop.GroupV.SetThree.Target

/-!
# The target of set 3 as the sum of its tables and of the final integrals

`exists_setThreeTables` is the statement about the tables that the coefficient of set 3 uses. Its
hypotheses are the tests of the joined tables and of their remaining rows.
-/

open Finset
open QED.FourLoop.GroupV.RemainingRows
open QED.FourLoop.GroupV.Relations (JoinFile JoinTable)

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree

/-- **The tables of set 3.** If the lists of the tables `A`, `B` and `C` and their remaining rows
pass the tests, the target of set 3 is a combination of three tables with the properties `Good`,
plus the 123 final integrals, in each order from `-12` to `4` in `d - 4`. -/
theorem exists_setThreeTables {fA fB fC : List JoinFile} {A B C : List JoinTable}
    {tA tB tC : List ℕ}
    (hA : Usual.CheckedLists fA A tA) (hB : Wide.CheckedLists fB B tB)
    (hC : Wide.CheckedLists fC C tC)
    {s : ℚ} (h : RemainingTests setThreeTarget finalItems s A B C tA tB tC) :
    ∃ (a : Tab) (b c : WideTab), a.Good hostLabels ∧ (b.Good hostLabels ∧ c.Good hostLabels) ∧
      ∀ y, Relations.LabOk y → Relations.zeroLab y = false → ∀ k : ℕ, k < 17 →
        polynomialOrder (setThreeTarget.coefficientsOf y) ((k : ℤ) - 12) =
          1 * tableOrder a.Den (a.g y) ((k : ℤ) - 12) +
          s * (Relations.Wide.ordC b.Den (b.g y) ((k : ℤ) - 12) +
            Relations.Wide.ordC c.Den (c.g y) ((k : ℤ) - 12)) +
          ∑ i ∈ range 123, finalCoefficient i ((k : ℤ) - 12) *
            shellCoefficient (finalFunction i) y :=
  exists_tables_of_tests hA hB hC h
    (f := fun y k => ∑ i ∈ range 123, finalCoefficient i ((k : ℤ) - 12) *
      shellCoefficient (finalFunction i) y) fun y k _ => itemSum_finalItems y k

end QED.FourLoop.GroupV.SetThree
