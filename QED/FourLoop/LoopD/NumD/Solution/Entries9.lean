/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Solution.Data

/-!
# The test of the expressions, part 9
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Solution

open QED.FourLoop.LoopB.Passage

theorem S.entries_ok90 : GroupData.rangeAll
    (S.entryOk) (nat_lit 9000) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok91 : GroupData.rangeAll
    (S.entryOk) (nat_lit 9100) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok92 : GroupData.rangeAll
    (S.entryOk) (nat_lit 9200) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok93 : GroupData.rangeAll
    (S.entryOk) (nat_lit 9300) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok94 : GroupData.rangeAll
    (S.entryOk) (nat_lit 9400) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok95 : GroupData.rangeAll
    (S.entryOk) (nat_lit 9500) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok96 : GroupData.rangeAll
    (S.entryOk) (nat_lit 9600) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok97 : GroupData.rangeAll
    (S.entryOk) (nat_lit 9700) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok98 : GroupData.rangeAll
    (S.entryOk) (nat_lit 9800) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok99 : GroupData.rangeAll
    (S.entryOk) (nat_lit 9900) (nat_lit 100) = true := by
  decide +kernel

end QED.FourLoop.LoopD.NumD.Solution
