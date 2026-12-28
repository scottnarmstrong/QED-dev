/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Solution.Data

/-!
# The test of the expressions, part 1
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Solution

open QED.FourLoop.LoopB.Passage

theorem S.entries_ok10 : GroupData.rangeAll
    (S.entryOk) (nat_lit 1000) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok11 : GroupData.rangeAll
    (S.entryOk) (nat_lit 1100) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok12 : GroupData.rangeAll
    (S.entryOk) (nat_lit 1200) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok13 : GroupData.rangeAll
    (S.entryOk) (nat_lit 1300) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok14 : GroupData.rangeAll
    (S.entryOk) (nat_lit 1400) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok15 : GroupData.rangeAll
    (S.entryOk) (nat_lit 1500) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok16 : GroupData.rangeAll
    (S.entryOk) (nat_lit 1600) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok17 : GroupData.rangeAll
    (S.entryOk) (nat_lit 1700) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok18 : GroupData.rangeAll
    (S.entryOk) (nat_lit 1800) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok19 : GroupData.rangeAll
    (S.entryOk) (nat_lit 1900) (nat_lit 100) = true := by
  decide +kernel

end QED.FourLoop.LoopD.NumD.Solution
