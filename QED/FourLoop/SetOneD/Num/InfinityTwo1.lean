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

/-- The inverse, rows 10 to 19. -/
theorem two1 : Data.block data.testTwo 10 10 0 30 = true := by
  decide +kernel

end QED.FourLoop.QuenchedLoop.Num.Infinity
end
