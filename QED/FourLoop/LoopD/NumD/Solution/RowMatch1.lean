/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Solution.RowTest

/-!
# The equations are the stored ones, part 1
-/

public section

namespace QED.FourLoop.LoopD.NumD.Solution

open QED.FourLoop.LoopB.Passage

theorem rows_test3 : GroupData.rangeAll rowTest 99 33 = true := by decide +kernel

theorem rows_test4 : GroupData.rangeAll rowTest 132 33 = true := by decide +kernel

theorem rows_test5 : GroupData.rangeAll rowTest 165 33 = true := by decide +kernel

end QED.FourLoop.LoopD.NumD.Solution
