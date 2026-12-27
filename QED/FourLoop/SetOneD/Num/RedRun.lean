/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.RedData

/-!
# The reduction: the finite checks

The kernel evaluates the checks of `RedCheck` on the data of the reduction. In the columns of the
masters at rest, 36 and 37, the remainders vanish to a higher order in `t = d - 4`.
-/

@[expose] public section

namespace QED.FourLoop.QuenchedLoop.Num.Red

/-- The orders in `t` of the remainders of the system, for each master. -/
def orders : List ℕ := List.replicate 36 5 ++ [8, 8]

/-- The orders in `t` of the difference between the first row and its part in the system. -/
def orders₀ : List ℕ := List.replicate 36 7 ++ [10, 10]

/-- **The check of the closed system.** -/
theorem system_check : systemK 182 99 8 29 38 system orders = true := by decide +kernel

/-- **The check of the first row.** -/
theorem first_check : firstK 130 71 10 4 fac 36864 [4, 3, 1, 1, 2, 0, 3, 1, 1, 1, 1, 2, 2, 1, 2, 1]
    [0, 3, 1, 1, 2, 0, 3, 1, 1, 1, 1, 2, 2, 1, 2, 1] sums 442368 [0, 4, 3, 2, 4] chi comb0
    orders₀ = true := by decide +kernel

end QED.FourLoop.QuenchedLoop.Num.Red
