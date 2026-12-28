/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Solution.Data

/-!
# The test of the expressions, part 6
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Solution

open QED.FourLoop.LoopB.Passage

theorem S.entries_ok60 : GroupData.rangeAll
    (S.entryOk) (nat_lit 6000) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok61 : GroupData.rangeAll
    (S.entryOk) (nat_lit 6100) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok62 : GroupData.rangeAll
    (S.entryOk) (nat_lit 6200) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok63 : GroupData.rangeAll
    (S.entryOk) (nat_lit 6300) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok64 : GroupData.rangeAll
    (S.entryOk) (nat_lit 6400) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok65 : GroupData.rangeAll
    (S.entryOk) (nat_lit 6500) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok66 : GroupData.rangeAll
    (S.entryOk) (nat_lit 6600) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok67 : GroupData.rangeAll
    (S.entryOk) (nat_lit 6700) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok68 : GroupData.rangeAll
    (S.entryOk) (nat_lit 6800) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok69 : GroupData.rangeAll
    (S.entryOk) (nat_lit 6900) (nat_lit 100) = true := by
  decide +kernel

end QED.FourLoop.LoopD.NumD.Solution
