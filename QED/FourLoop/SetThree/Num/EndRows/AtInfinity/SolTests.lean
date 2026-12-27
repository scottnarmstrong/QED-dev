/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.EndSolSound
public import QED.FourLoop.SetThree.Num.EndRows.AtInfinity.SolData
public import QED.FourLoop.SetThree.Num.EndRows.AtInfinity.Tests
import Mathlib.Tactic.IntervalCases

/-!
# The tests for the approximate solution at infinity

All tests are proved by evaluation in the kernel, from the integers of the data.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.AtInfinity
open QED.Quadrature.EndRow

theorem sol_width : sol.widthTest = true := by decide +kernel

theorem sol_test0 : sol.solTest cert 0 = true := by decide +kernel

theorem sol_test1 : sol.solTest cert 1 = true := by decide +kernel

theorem sol_test2 : sol.solTest cert 2 = true := by decide +kernel

theorem sol_test3 : sol.solTest cert 3 = true := by decide +kernel

theorem sol_size : sol.sizeTest cert 288 = true := by decide +kernel

theorem sol_limit : sol.limitTest cert 50 solLimit = true := by decide +kernel

/-- The values at `x = 1`. -/
theorem sol_ones : sol.ones = solOnes := by decide +kernel

/-- **All tests hold.** -/
theorem solPassed : sol.Passed cert 288 50 solLimit where
  width := sol_width
  sol j hj := by
    have hj : j < 4 := hj
    interval_cases j
    · exact sol_test0
    · exact sol_test1
    · exact sol_test2
    · exact sol_test3
  size := sol_size
  limit := sol_limit
  order := by decide +kernel

end QED.FourLoop.SetThree.Num.AtInfinity
end
