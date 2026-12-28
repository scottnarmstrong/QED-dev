/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Solution.Data

/-!
# The test of the expressions, part 3
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Solution

open QED.FourLoop.LoopB.Passage

theorem S.entries_ok30 : GroupData.rangeAll
    (S.entryOk) (nat_lit 3000) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok31 : GroupData.rangeAll
    (S.entryOk) (nat_lit 3100) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok32 : GroupData.rangeAll
    (S.entryOk) (nat_lit 3200) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok33 : GroupData.rangeAll
    (S.entryOk) (nat_lit 3300) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok34 : GroupData.rangeAll
    (S.entryOk) (nat_lit 3400) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok35 : GroupData.rangeAll
    (S.entryOk) (nat_lit 3500) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok36 : GroupData.rangeAll
    (S.entryOk) (nat_lit 3600) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok37 : GroupData.rangeAll
    (S.entryOk) (nat_lit 3700) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok38 : GroupData.rangeAll
    (S.entryOk) (nat_lit 3800) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok39 : GroupData.rangeAll
    (S.entryOk) (nat_lit 3900) (nat_lit 100) = true := by
  decide +kernel

end QED.FourLoop.LoopD.NumD.Solution
