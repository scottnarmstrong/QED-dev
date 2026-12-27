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

/-- The inverse, rows 0 to 9. -/
theorem two0 : Data.block data.testTwo 0 10 0 30 = true := by
  decide +kernel

end QED.FourLoop.QuenchedLoop.Num.Infinity
end
