/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CentreColumns
public import QED.FourLoop.SetThree.Num.Disc.D4.Data

/-!
# The low orders of the residuals at `T = 4`, part 1

The first coefficients of the residuals of the columns are zero, so that the start has the order
`6`.
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem low4c0 : lowTest 6 disc4c0 = true := by decide +kernel

theorem low4c1 : lowTest 6 disc4c1 = true := by decide +kernel

theorem low4c2 : lowTest 6 disc4c2 = true := by decide +kernel

theorem low4c3 : lowTest 6 disc4c3 = true := by decide +kernel

theorem low4c4 : lowTest 6 disc4c4 = true := by decide +kernel

theorem low4c5 : lowTest 6 disc4c5 = true := by decide +kernel

theorem low4c6 : lowTest 6 disc4c6 = true := by decide +kernel

end QED.FourLoop.SetThree.Num.Final
end
