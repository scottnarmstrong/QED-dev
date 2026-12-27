/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.EndRows.AtSixteen.Data
public import QED.FourLoop.SetThree.Num.EndRows.System

/-!
# The tests for the rows at `T = 16`

All tests are proved by evaluation in the kernel.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.AtSixteen
open QED.Quadrature.EndRow

theorem side : cert.sideTest 16 = true := by decide +kernel

theorem rows : ∀ i < cert.n, cert.rowTest 16 i = true := by decide +kernel

/-- The tests of the system hold. -/
theorem passed : cert.Passed 16 where
  side := side
  rows := rows
  chain c hc := absurd hc (Nat.not_lt_zero c)
  expand := by decide +kernel
  pow := by decide +kernel

/-- The matrix belongs to the limit system. -/
theorem link : cert.linkAll [16, -7] [1] EndRows.innerSys = true := by decide +kernel

/-- **The test of the row**, with the error `2 ^ (-279)`. -/
theorem row_test : cert.singleTest row 279 = true := by decide +kernel

end QED.FourLoop.SetThree.Num.AtSixteen
end
