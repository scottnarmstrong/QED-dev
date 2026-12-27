/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CentreColumns
public import QED.FourLoop.SetThree.Num.Disc.D4.Data

/-!
# The low orders of the residuals at `T = 4`, part 2

The first coefficients of the residuals of the columns are zero, so that the start has the order
`6`.
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem low4c7 : lowTest 6 disc4c7 = true := by decide +kernel

theorem low4c8 : lowTest 6 disc4c8 = true := by decide +kernel

theorem low4c9 : lowTest 6 disc4c9 = true := by decide +kernel

theorem low4c10 : lowTest 6 disc4c10 = true := by decide +kernel

theorem low4c11 : lowTest 6 disc4c11 = true := by decide +kernel

theorem low4c12 : lowTest 6 disc4c12 = true := by decide +kernel

theorem low4c13 : lowTest 6 disc4c13 = true := by decide +kernel

end QED.FourLoop.SetThree.Num.Final
end
