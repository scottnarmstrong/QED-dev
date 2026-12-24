/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jDomPoly

/-!
# Kernel check for the forest sum of f3j: the piece differenced in both parameters

The kernel recomputes the numerator `jpY1` from the table of f3j, checks the factorisation of the
powers of `1 - y`, and checks the exponent condition `jpOk` for every monomial that occurs in the
bound of this piece. The four pieces are in four modules to bound the memory of each.
-/

public section

namespace QED.ThreeLoopE.SetEF3j

theorem jpChk_Y1 :
    jpChk (fun m => (jpDt m).all fun m' => (jpDs m').all (jpOk true true)) jpY1 =
      true := by
  decide +kernel

end QED.ThreeLoopE.SetEF3j
