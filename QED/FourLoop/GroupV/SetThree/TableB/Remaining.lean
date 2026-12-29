/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.TableB.Remaining01
public import QED.FourLoop.GroupV.RemainingRows.TargetReduction

/-!
# All remaining rows of table B of set 3

The table `B` as a tested list of files and tables (`checkedLists`), and its remaining rows as the
exceptions `Remaining01.entries` (`remainingTables`).
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.TableB

open RemainingRows

/-- **Table B is a tested list** of files and tables. -/
theorem checkedLists : Wide.CheckedLists Joined.files Joined.tables Joined.totals where
  joined := Joined.joined
  tableProofs := ⟨⟨Closing01.EN, Closing01.OC⟩, trivial⟩
  stops := by decide +kernel

/-- **The remaining rows of table B** outside the vanishing sectors. -/
theorem remainingTables :
    Wide.Tables Joined.tables Joined.totals (Remaining01.entries ++ []) :=
  .cons Remaining01.piece .nil

end QED.FourLoop.GroupV.SetThree.TableB
