/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetTwoB.TwinStartFarEndRow

/-!
# The end t = infinity of the integration in t: tests

Evaluated by the kernel.
-/

@[expose] public section
namespace QED.ChainPilot.Twin.Space.Start.FarData
open QED.Quadrature.Residual QED.Quadrature.RegularEnd.Check

/-- The rows of the integrands. -/
theorem four : all (fun k => Data.block (data.testFour (rowData k)) 0 1 0 16) 0 40 = true := by
  decide +kernel

/-- The constants of the rows. -/
theorem norm : all (fun k => data.testNorm (rowData k)) 0 40 = true := by
  decide +kernel

end QED.ChainPilot.Twin.Space.Start.FarData
end
