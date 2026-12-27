/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetTwoB.TwinStartNearEndStart

/-!
# The end t = s of the integration in t: tests

Evaluated by the kernel.
-/

@[expose] public section
namespace QED.ChainPilot.Twin.Space.Start.NearData
open QED.Quadrature.Residual QED.Quadrature.RegularEnd.Check


/-- The powers of the nilpotent matrix. -/
theorem pow : data.testPow leadData = true := by
  decide +kernel

/-- The equations of the leading terms. -/
theorem equations : all (fun k => data.testEq (nth 0 [0, 5, 6, 7, 8, 9] k, data.h, 0)) 0 6 =
  true := by
  decide +kernel

/-- The equation of the coefficient of the square. -/
theorem square : data.testEq (4, data.h + 4, 0) = true := by
  decide +kernel

/-- The equation of the coefficient with the logarithm. -/
theorem logarithm : data.testEq (4, data.h + 4, 1) = true := by
  decide +kernel

end QED.ChainPilot.Twin.Space.Start.NearData
end
