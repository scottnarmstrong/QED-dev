/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.Solution.Data
public import QED.FourLoop.LoopB.SolvedTablesText
public meta import QED.FourLoop.LoopB.SolvedTablesText

/-!
# The test of the expressions, part 3
-/

@[expose] public section

namespace QED.FourLoop.LoopB.NumB.Solution

open QED.FourLoop.LoopB.Passage

theorem S.entries_ok24 : GroupData.rangeAll S.entryOk (nat_lit 2400) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok25 : GroupData.rangeAll S.entryOk (nat_lit 2500) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok26 : GroupData.rangeAll S.entryOk (nat_lit 2600) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok27 : GroupData.rangeAll S.entryOk (nat_lit 2700) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok28 : GroupData.rangeAll S.entryOk (nat_lit 2800) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok29 : GroupData.rangeAll S.entryOk (nat_lit 2900) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok30 : GroupData.rangeAll S.entryOk (nat_lit 3000) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok31 : GroupData.rangeAll S.entryOk (nat_lit 3100) (nat_lit 1) = true := by
  decide +kernel

end QED.FourLoop.LoopB.NumB.Solution
