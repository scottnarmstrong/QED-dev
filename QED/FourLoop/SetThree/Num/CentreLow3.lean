/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CentreColumns
public import QED.FourLoop.SetThree.Num.Disc.D4.Data

/-!
# The low orders of the residuals at `T = 4`, part 3

The first coefficients of the residuals of the columns are zero, so that the start has the order
`6`.
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

theorem low4c14 : lowTest 6 disc4c14 = true := by decide +kernel

theorem low4c15 : lowTest 6 disc4c15 = true := by decide +kernel

theorem low4c16 : lowTest 6 disc4c16 = true := by decide +kernel

theorem low4c17 : lowTest 6 disc4c17 = true := by decide +kernel

theorem low4c18 : lowTest 6 disc4c18 = true := by decide +kernel

theorem low4c19 : lowTest 6 disc4c19 = true := by decide +kernel

theorem low4c20 : lowTest 6 disc4c20 = true := by decide +kernel

end QED.FourLoop.SetThree.Num.Final
end
