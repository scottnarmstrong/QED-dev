/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOneD.Num.InfinityData

/-!
# The end `y = 1`: tests

Evaluated by the kernel.
-/

@[expose] public section
namespace QED.FourLoop.QuenchedLoop.Num.Infinity
open QED.Quadrature.Residual QED.Quadrature.RegularEnd.Check

/-- The size of U. -/
theorem three : Data.block data.testThree 0 30 0 30 = true := by
  decide +kernel

/-- The weights and the normal form. -/
theorem matrix_rows : all data.testRow 0 30 = true := by
  decide +kernel

/-- The denominator. -/
theorem den : data.testD = true := by
  decide +kernel

/-- The nilpotent matrix. -/
theorem nil_ : data.testNil = true := by
  decide +kernel

end QED.FourLoop.QuenchedLoop.Num.Infinity
end
