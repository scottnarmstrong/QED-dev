/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.ReductionIdentity

/-!
# The kernel checks of the fluxes for the angle terms
-/

public section

namespace QED.FourLoop.SetFourA.Num.Reduction

open Expr

/-- The flux of the field through the edge `x = 0` is odd. -/
theorem angle_fluxX : isZero (fluxX (fieldE xFieldAngle))
    [40, 542, 7066, 78830, 294705] = true := by
  decide +kernel

/-- The flux of the field through the edge `y = 0` is odd. -/
theorem angle_fluxY : isZero (fluxY (fieldE yFieldAngle))
    [1, 1, 1, 1, 1] = true := by
  decide +kernel

/-- The flux of the field through the edge `x + y = 1` is odd. -/
theorem angle_fluxZ : isZero (fluxZ (fieldE xFieldAngle) (fieldE yFieldAngle))
    [47, 686, 9629, 116943, 701655] = true := by
  decide +kernel

end QED.FourLoop.SetFourA.Num.Reduction

end
