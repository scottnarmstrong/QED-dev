/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jDomPoly

/-!
# Kernel check for the forest sum of f3j: the factorisation of `jpY2`

The kernel recomputes the numerator `jpY2` from the table of f3j and checks the factorisation of the
powers of `1 - y`. The exponents are checked in `QED.ThreeLoopE.SetEF3jDomCheckY2`; the two checks
are in two modules to bound the memory of each.
-/

public section

namespace QED.ThreeLoopE.SetEF3j

theorem jpId_Y2 : jpId jpY2 = true := by decide +kernel

end QED.ThreeLoopE.SetEF3j
