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
# The test of the expressions, part 2
-/

@[expose] public section

namespace QED.FourLoop.LoopB.NumB.Solution

open QED.FourLoop.LoopB.Passage

theorem S.entries_ok16 : GroupData.rangeAll S.entryOk (nat_lit 1600) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok17 : GroupData.rangeAll S.entryOk (nat_lit 1700) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok18 : GroupData.rangeAll S.entryOk (nat_lit 1800) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok19 : GroupData.rangeAll S.entryOk (nat_lit 1900) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok20 : GroupData.rangeAll S.entryOk (nat_lit 2000) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok21 : GroupData.rangeAll S.entryOk (nat_lit 2100) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok22 : GroupData.rangeAll S.entryOk (nat_lit 2200) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok23 : GroupData.rangeAll S.entryOk (nat_lit 2300) (nat_lit 100) = true := by
  decide +kernel

end QED.FourLoop.LoopB.NumB.Solution
