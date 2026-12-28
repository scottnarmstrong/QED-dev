/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Solution.Data

/-!
# The test of the expressions, part 4
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Solution

open QED.FourLoop.LoopB.Passage

theorem S.entries_ok40 : GroupData.rangeAll
    (S.entryOk) (nat_lit 4000) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok41 : GroupData.rangeAll
    (S.entryOk) (nat_lit 4100) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok42 : GroupData.rangeAll
    (S.entryOk) (nat_lit 4200) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok43 : GroupData.rangeAll
    (S.entryOk) (nat_lit 4300) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok44 : GroupData.rangeAll
    (S.entryOk) (nat_lit 4400) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok45 : GroupData.rangeAll
    (S.entryOk) (nat_lit 4500) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok46 : GroupData.rangeAll
    (S.entryOk) (nat_lit 4600) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok47 : GroupData.rangeAll
    (S.entryOk) (nat_lit 4700) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok48 : GroupData.rangeAll
    (S.entryOk) (nat_lit 4800) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok49 : GroupData.rangeAll
    (S.entryOk) (nat_lit 4900) (nat_lit 100) = true := by
  decide +kernel

end QED.FourLoop.LoopD.NumD.Solution
