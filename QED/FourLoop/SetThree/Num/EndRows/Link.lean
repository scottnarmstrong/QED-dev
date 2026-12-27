/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.EndRows.System
public import QED.FourLoop.SetThree.Num.EndRows.AtInfinity.Data
public import QED.FourLoop.SetThree.Num.EndRows.AtZero.Data

/-!
# The data at the two ends belong to the limit system

The variables are `T = (32 + 8 x) / x` near infinity and `T = 6 x ^ 2 / (13 + 3 x ^ 2)` near `0`.
The comparison is a kernel check for each entry of the matrices.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.EndRows

theorem link_infinity : AtInfinity.cert.linkAll [32, 8] [0, 1] (endSys 3) = true := by
  decide +kernel

theorem link_zero : AtZero.cert.linkAll [0, 0, 6] [13, 0, 3] (endSys 4) = true := by
  decide +kernel

end QED.FourLoop.SetThree.Num.EndRows
end
