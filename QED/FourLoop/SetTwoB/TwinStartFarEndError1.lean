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


/-- The influence of the errors of the start vector, numbers 20 to 39. -/
theorem error1 : all (fun k => data.testError (rowData k)
    { startData with A := [nth zero results k] } (nth 0 inputs k)) 20 20 = true := by
  decide +kernel

end QED.ChainPilot.Twin.Space.Start.FarData
end
