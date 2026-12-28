/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solved.Data
public import QED.FourLoop.LoopB.SolvedTablesText
public meta import QED.FourLoop.LoopB.SolvedTablesText

/-!
# The test of the expressions, part 2
-/

@[expose] public section

namespace QED.FourLoop.LoopC.NumC.Solved

open QED.FourLoop.LoopB.Passage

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

theorem S.entries_ok24 : GroupData.rangeAll S.entryOk (nat_lit 2400) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok25 : GroupData.rangeAll S.entryOk (nat_lit 2500) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok26 : GroupData.rangeAll S.entryOk (nat_lit 2600) (nat_lit 100) = true := by
  decide +kernel

end QED.FourLoop.LoopC.NumC.Solved
