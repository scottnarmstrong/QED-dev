/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Solution.Data

/-!
# The test of the expressions, part 0
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Solution

open QED.FourLoop.LoopB.Passage

theorem S.entries_ok0 : GroupData.rangeAll
    (S.entryOk) (nat_lit 0) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok1 : GroupData.rangeAll
    (S.entryOk) (nat_lit 100) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok2 : GroupData.rangeAll
    (S.entryOk) (nat_lit 200) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok3 : GroupData.rangeAll
    (S.entryOk) (nat_lit 300) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok4 : GroupData.rangeAll
    (S.entryOk) (nat_lit 400) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok5 : GroupData.rangeAll
    (S.entryOk) (nat_lit 500) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok6 : GroupData.rangeAll
    (S.entryOk) (nat_lit 600) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok7 : GroupData.rangeAll
    (S.entryOk) (nat_lit 700) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok8 : GroupData.rangeAll
    (S.entryOk) (nat_lit 800) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok9 : GroupData.rangeAll
    (S.entryOk) (nat_lit 900) (nat_lit 100) = true := by
  decide +kernel

end QED.FourLoop.LoopD.NumD.Solution
