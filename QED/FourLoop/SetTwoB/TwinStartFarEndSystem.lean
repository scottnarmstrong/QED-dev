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


/-- The system. -/
theorem system : data.testSystem farDen farNum = true := by
  decide +kernel

/-- The rows. -/
theorem list : (List.finRange 40).all fun k : Fin 40 =>
    data.testList (row k) farDen (farRowNum k) = true := by
  decide +kernel

end QED.ChainPilot.Twin.Space.Start.FarData
end
