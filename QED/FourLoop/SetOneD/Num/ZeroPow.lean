/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOneD.Num.ZeroLeadData

/-!
# The end `y = 0`: tests

Evaluated by the kernel.
-/

@[expose] public section
namespace QED.FourLoop.QuenchedLoop.Num.Zero
open QED.Quadrature.Residual QED.Quadrature.RegularEnd.Check

/-- The powers of the nilpotent matrix. -/
theorem pow : data.testPow leadData = true := by
  decide +kernel

/-- The equations. -/
theorem equations : all (fun t => data.testEq (Data.eqn leadData t)) 0 30 = true := by
  decide +kernel

end QED.FourLoop.QuenchedLoop.Num.Zero
end
