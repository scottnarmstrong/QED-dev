/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Solution.Data

/-!
# The test of the expressions, part 5
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Solution

open QED.FourLoop.LoopB.Passage

theorem S.entries_ok50 : GroupData.rangeAll
    (S.entryOk) (nat_lit 5000) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok51 : GroupData.rangeAll
    (S.entryOk) (nat_lit 5100) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok52 : GroupData.rangeAll
    (S.entryOk) (nat_lit 5200) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok53 : GroupData.rangeAll
    (S.entryOk) (nat_lit 5300) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok54 : GroupData.rangeAll
    (S.entryOk) (nat_lit 5400) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok55 : GroupData.rangeAll
    (S.entryOk) (nat_lit 5500) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok56 : GroupData.rangeAll
    (S.entryOk) (nat_lit 5600) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok57 : GroupData.rangeAll
    (S.entryOk) (nat_lit 5700) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok58 : GroupData.rangeAll
    (S.entryOk) (nat_lit 5800) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok59 : GroupData.rangeAll
    (S.entryOk) (nat_lit 5900) (nat_lit 100) = true := by
  decide +kernel

end QED.FourLoop.LoopD.NumD.Solution
