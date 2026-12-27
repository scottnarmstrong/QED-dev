/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.ReductionIdentity

/-!
# The kernel checks of the fluxes for the rational rest
-/

public section

namespace QED.FourLoop.SetFourA.Num.Reduction

open Expr

/-- The flux of the field through the edge `x = 0` is odd. -/
theorem rest_fluxX : isZero (fluxX (fieldE xFieldRest))
    [25, 168, 910, 5644, 20208] = true := by
  decide +kernel

/-- The flux of the field through the edge `y = 0` is odd. -/
theorem rest_fluxY : isZero (fluxY (fieldE yFieldRest))
    [1, 1, 1, 1, 1] = true := by
  decide +kernel

/-- The flux of the field through the edge `x + y = 1` is odd. -/
theorem rest_fluxZ : isZero (fluxZ (fieldE xFieldRest) (fieldE yFieldRest))
    [30, 233, 1482, 10626, 63753] = true := by
  decide +kernel

end QED.FourLoop.SetFourA.Num.Reduction

end
