/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetTwoB.TwinStartFarEndData

/-!
# The end t = infinity of the integration in t: tests

Evaluated by the kernel.
-/

@[expose] public section
namespace QED.ChainPilot.Twin.Space.Start.FarData
open QED.Quadrature.Residual QED.Quadrature.RegularEnd.Check

/-- The inverse. -/
theorem two : Data.block data.testTwo 0 16 0 16 = true := by
  decide +kernel

/-- The size of U. -/
theorem three : Data.block data.testThree 0 16 0 16 = true := by
  decide +kernel

/-- The weights and the normal form. -/
theorem matrix_rows : all data.testRow 0 16 = true := by
  decide +kernel

/-- The denominator. -/
theorem den : data.testD = true := by
  decide +kernel

/-- The nilpotent matrix. -/
theorem nil_ : data.testNil = true := by
  decide +kernel

end QED.ChainPilot.Twin.Space.Start.FarData
end
