/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Solution.Data

/-!
# The test of the expressions, part 12
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Solution

open QED.FourLoop.LoopB.Passage

theorem S.entries_ok120 : GroupData.rangeAll
    (S.entryOk) (nat_lit 12000) (nat_lit 100) = true := by
  decide +kernel

theorem S.entries_ok121 : GroupData.rangeAll
    (S.entryOk) (nat_lit 12100) (nat_lit 1) = true := by
  decide +kernel

end QED.FourLoop.LoopD.NumD.Solution
