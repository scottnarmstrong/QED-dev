/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Solution.Data

/-!
# The test of the expressions, part 10
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Solution

open QED.FourLoop.LoopB.Passage

theorem S.entries_ok100 : GroupData.rangeAll
    (S.entryOk) (nat_lit 10000) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok101 : GroupData.rangeAll
    (S.entryOk) (nat_lit 10100) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok102 : GroupData.rangeAll
    (S.entryOk) (nat_lit 10200) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok103 : GroupData.rangeAll
    (S.entryOk) (nat_lit 10300) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok104 : GroupData.rangeAll
    (S.entryOk) (nat_lit 10400) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok105 : GroupData.rangeAll
    (S.entryOk) (nat_lit 10500) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok106 : GroupData.rangeAll
    (S.entryOk) (nat_lit 10600) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok107 : GroupData.rangeAll
    (S.entryOk) (nat_lit 10700) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok108 : GroupData.rangeAll
    (S.entryOk) (nat_lit 10800) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok109 : GroupData.rangeAll
    (S.entryOk) (nat_lit 10900) (nat_lit 100) = true := by
  decide +kernel

end QED.FourLoop.LoopD.NumD.Solution
