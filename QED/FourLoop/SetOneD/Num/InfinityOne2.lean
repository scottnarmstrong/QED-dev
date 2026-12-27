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

/-- The system, rows 20 to 29. -/
theorem one2 : Data.block data.testOne 20 10 0 30 = true := by
  decide +kernel

end QED.FourLoop.QuenchedLoop.Num.Infinity
end
