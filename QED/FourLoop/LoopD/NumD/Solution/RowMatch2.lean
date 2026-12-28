/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Solution.RowTest

/-!
# The equations are the stored ones, part 2
-/

public section

namespace QED.FourLoop.LoopD.NumD.Solution

open QED.FourLoop.LoopB.Passage

theorem rows_test6 : GroupData.rangeAll rowTest 198 33 = true := by decide +kernel

theorem rows_test7 : GroupData.rangeAll rowTest 231 33 = true := by decide +kernel

theorem rows_test8 : GroupData.rangeAll rowTest 264 33 = true := by decide +kernel

end QED.FourLoop.LoopD.NumD.Solution
