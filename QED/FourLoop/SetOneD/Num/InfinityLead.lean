/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOneD.Num.InfinityLeadData

/-!
# The end `y = 1`: tests

Evaluated by the kernel.
-/

@[expose] public section
namespace QED.FourLoop.QuenchedLoop.Num.Infinity
open QED.Quadrature.Residual QED.Quadrature.RegularEnd.Check

/-- The powers of the nilpotent matrix. -/
theorem pow : data.testPow leadData = true := by
  decide +kernel

/-- The equation. -/
theorem equations : data.testEq (29, data.h, 0) = true := by
  decide +kernel

end QED.FourLoop.QuenchedLoop.Num.Infinity
end
