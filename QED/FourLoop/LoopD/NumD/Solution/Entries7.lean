/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Solution.Data

/-!
# The test of the expressions, part 7
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Solution

open QED.FourLoop.LoopB.Passage

theorem S.entries_ok70 : GroupData.rangeAll
    (S.entryOk) (nat_lit 7000) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok71 : GroupData.rangeAll
    (S.entryOk) (nat_lit 7100) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok72 : GroupData.rangeAll
    (S.entryOk) (nat_lit 7200) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok73 : GroupData.rangeAll
    (S.entryOk) (nat_lit 7300) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok74 : GroupData.rangeAll
    (S.entryOk) (nat_lit 7400) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok75 : GroupData.rangeAll
    (S.entryOk) (nat_lit 7500) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok76 : GroupData.rangeAll
    (S.entryOk) (nat_lit 7600) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok77 : GroupData.rangeAll
    (S.entryOk) (nat_lit 7700) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok78 : GroupData.rangeAll
    (S.entryOk) (nat_lit 7800) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok79 : GroupData.rangeAll
    (S.entryOk) (nat_lit 7900) (nat_lit 100) = true := by
  decide +kernel

end QED.FourLoop.LoopD.NumD.Solution
