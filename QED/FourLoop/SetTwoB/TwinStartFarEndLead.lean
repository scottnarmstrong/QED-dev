/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetTwoB.TwinStartFarEndStart

/-!
# The end t = infinity of the integration in t: tests

Evaluated by the kernel.
-/

@[expose] public section
namespace QED.ChainPilot.Twin.Space.Start.FarData
open QED.Quadrature.Residual QED.Quadrature.RegularEnd.Check


/-- The powers of the nilpotent matrix. -/
theorem pow : data.testPow leadData = true := by
  decide +kernel

/-- The equations. -/
theorem equations : all (fun t => data.testEq
    (QED.Quadrature.RegularEnd.Check.Data.eqn leadData t)) 0 16 = true := by
  decide +kernel

/-- The left inverse. -/
theorem inverse : all (fun i => data.testInv leadData i) 0 16 = true := by
  decide +kernel

end QED.ChainPilot.Twin.Space.Start.FarData
end
