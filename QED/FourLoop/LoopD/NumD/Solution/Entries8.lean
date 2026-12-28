/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Solution.Data

/-!
# The test of the expressions, part 8
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Solution

open QED.FourLoop.LoopB.Passage

theorem S.entries_ok80 : GroupData.rangeAll
    (S.entryOk) (nat_lit 8000) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok81 : GroupData.rangeAll
    (S.entryOk) (nat_lit 8100) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok82 : GroupData.rangeAll
    (S.entryOk) (nat_lit 8200) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok83 : GroupData.rangeAll
    (S.entryOk) (nat_lit 8300) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok84 : GroupData.rangeAll
    (S.entryOk) (nat_lit 8400) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok85 : GroupData.rangeAll
    (S.entryOk) (nat_lit 8500) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok86 : GroupData.rangeAll
    (S.entryOk) (nat_lit 8600) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok87 : GroupData.rangeAll
    (S.entryOk) (nat_lit 8700) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok88 : GroupData.rangeAll
    (S.entryOk) (nat_lit 8800) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok89 : GroupData.rangeAll
    (S.entryOk) (nat_lit 8900) (nat_lit 100) = true := by
  decide +kernel

end QED.FourLoop.LoopD.NumD.Solution
