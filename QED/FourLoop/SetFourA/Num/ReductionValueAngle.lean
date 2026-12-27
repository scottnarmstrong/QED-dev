/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.ReductionIdentity

/-!
# The first half of the kernel check of the certificate for the angle terms

The values of the test at `y = 1, 2, 4, 8`; the rest is in the file `ReductionCheckAngle`.
-/

@[expose] public section

namespace QED.FourLoop.SetFourA.Num.Reduction

open Expr

/-- The exponents of the four coordinates in the test. -/
def angleExps : List ℕ := [95, 1482, 22302, 292948]

/-- The value of the test at `y = 1`. -/
theorem angle_value0 : valueY 0 angleId angleExps = true := by
  decide +kernel

/-- The value of the test at `y = 2`. -/
theorem angle_value1 : valueY 1 angleId angleExps = true := by
  decide +kernel

/-- The value of the test at `y = 4`. -/
theorem angle_value2 : valueY 2 angleId angleExps = true := by
  decide +kernel

/-- The value of the test at `y = 8`. -/
theorem angle_value3 : valueY 3 angleId angleExps = true := by
  decide +kernel

end QED.FourLoop.SetFourA.Num.Reduction

end
