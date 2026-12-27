/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.ReductionIdentity

/-!
# The first half of the kernel check of the certificate for the roots

The values of the test at `y = 1, 2, 4, 8`; the rest is in the file `ReductionCheckRoot`.
-/

@[expose] public section

namespace QED.FourLoop.SetFourA.Num.Reduction

open Expr

/-- The exponents of the four coordinates in the test. -/
def rootExps : List ℕ := [106, 1862, 30081, 511542]

/-- The value of the test at `y = 1`. -/
theorem root_value0 : valueY 0 rootId rootExps = true := by
  decide +kernel

/-- The value of the test at `y = 2`. -/
theorem root_value1 : valueY 1 rootId rootExps = true := by
  decide +kernel

/-- The value of the test at `y = 4`. -/
theorem root_value2 : valueY 2 rootId rootExps = true := by
  decide +kernel

/-- The value of the test at `y = 8`. -/
theorem root_value3 : valueY 3 rootId rootExps = true := by
  decide +kernel

end QED.FourLoop.SetFourA.Num.Reduction

end
