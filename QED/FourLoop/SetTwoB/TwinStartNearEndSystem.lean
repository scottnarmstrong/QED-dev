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


/-- The system. -/
theorem system : data.testSystem nearDen nearNum = true := by
  decide +kernel

/-- The rows. -/
theorem list : (List.finRange 40).all fun k : Fin 40 =>
    data.testList (row k) nearDen (fun j => nearNum (16 + k) j) = true := by
  decide +kernel

end QED.ChainPilot.Twin.Space.Start.NearData
end
