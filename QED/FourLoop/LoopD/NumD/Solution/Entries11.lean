/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Solution.Data

/-!
# The test of the expressions, part 11
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Solution

open QED.FourLoop.LoopB.Passage

theorem S.entries_ok110 : GroupData.rangeAll
    (S.entryOk) (nat_lit 11000) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok111 : GroupData.rangeAll
    (S.entryOk) (nat_lit 11100) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok112 : GroupData.rangeAll
    (S.entryOk) (nat_lit 11200) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok113 : GroupData.rangeAll
    (S.entryOk) (nat_lit 11300) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok114 : GroupData.rangeAll
    (S.entryOk) (nat_lit 11400) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok115 : GroupData.rangeAll
    (S.entryOk) (nat_lit 11500) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok116 : GroupData.rangeAll
    (S.entryOk) (nat_lit 11600) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok117 : GroupData.rangeAll
    (S.entryOk) (nat_lit 11700) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok118 : GroupData.rangeAll
    (S.entryOk) (nat_lit 11800) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok119 : GroupData.rangeAll
    (S.entryOk) (nat_lit 11900) (nat_lit 100) = true := by
  decide +kernel

end QED.FourLoop.LoopD.NumD.Solution
