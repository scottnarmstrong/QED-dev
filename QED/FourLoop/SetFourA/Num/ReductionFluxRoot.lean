/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.ReductionIdentity

/-!
# The kernel checks of the fluxes for the roots
-/

public section

namespace QED.FourLoop.SetFourA.Num.Reduction

open Expr

/-- The flux of the field through the edge `x = 0` is odd. -/
theorem root_fluxX : isZero (fluxX (fieldE xFieldRoot))
    [45, 699, 9902, 148596, 566777] = true := by
  decide +kernel

/-- The flux of the field through the edge `y = 0` is odd. -/
theorem root_fluxY : isZero (fluxY (fieldE yFieldRoot))
    [1, 1, 1, 1, 1] = true := by
  decide +kernel

/-- The flux of the field through the edge `x + y = 1` is odd. -/
theorem root_fluxZ : isZero (fluxZ (fieldE xFieldRoot) (fieldE yFieldRoot))
    [51, 845, 12807, 204987, 1229919] = true := by
  decide +kernel

end QED.FourLoop.SetFourA.Num.Reduction

end
