/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jDomPoly

/-!
# Kernel checks for the forest sum of f3j

For each of the four pieces of the regrouped forest sum the kernel recomputes the numerator from
the table of f3j, checks the factorisation of the powers of `1 - y`, and checks the exponent
condition `jdOk` for every monomial of the piece after its derivatives.
-/

public section

namespace QED.ThreeLoopE.SetEF3j

theorem jpChk_Y1 : jpChk (fun m => (jpDt m).all fun m' => (jpDs m').all (jdOk true true)) jpY1 =
    true := by decide +kernel

theorem jpChk_Y2 : jpChk (fun m => (jpDs m).all (jdOk true false)) jpY2 = true := by
  decide +kernel

theorem jpChk_Y3 : jpChk (fun m => (jpDt m).all (jdOk false true)) jpY3 = true := by
  decide +kernel

theorem jpChk_Y4 : jpChk (jdOk false false) jpY4 = true := by decide +kernel

end QED.ThreeLoopE.SetEF3j
