/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Solution.RowTest

/-!
# The equations are the stored ones, part 0
-/

public section

namespace QED.FourLoop.LoopD.NumD.Solution

open QED.FourLoop.LoopB.Passage

theorem rows_test0 : GroupData.rangeAll rowTest 0 33 = true := by decide +kernel

theorem rows_test1 : GroupData.rangeAll rowTest 33 33 = true := by decide +kernel

theorem rows_test2 : GroupData.rangeAll rowTest 66 33 = true := by decide +kernel

theorem row297_test : and (Nat.beq E.q0.c 1715) (coefTest 297 E.q0.a E.q0.s) = true := by
  decide +kernel

theorem row298_test : matchCols D.col funOk (extend (Row.eqCoef lim)) N
    (E.q1.form.drop 11).reverse = true := by
  decide +kernel

end QED.FourLoop.LoopD.NumD.Solution
