/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CentreColumns
public import QED.FourLoop.SetThree.Num.Disc.D4.Data

/-!
# The low orders of the residuals at `T = 4`, part 4

The first coefficients of the residuals of the columns are zero, so that the start has the order
`6`.
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem low4c21 : lowTest 6 disc4c21 = true := by decide +kernel

theorem low4c22 : lowTest 6 disc4c22 = true := by decide +kernel

theorem low4c23 : lowTest 6 disc4c23 = true := by decide +kernel

theorem low4c24 : lowTest 6 disc4c24 = true := by decide +kernel

theorem low4c25 : lowTest 6 disc4c25 = true := by decide +kernel

end QED.FourLoop.SetThree.Num.Final
end
