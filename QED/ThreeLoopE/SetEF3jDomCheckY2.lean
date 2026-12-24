/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jDomSplitY2

/-!
# Kernel check for the forest sum of f3j: the piece differenced in `s`

The kernel recomputes the numerator `jpY2` from the table of f3j and checks the exponent condition
`jpOk` for every monomial that occurs in the bound of this piece. The factorisation of the powers of
`1 - y` is checked in `QED.ThreeLoopE.SetEF3jDomSplitY2`.
-/

public section

namespace QED.ThreeLoopE.SetEF3j

theorem jpAll_Y2 : jpAll (fun m => (jpDs m).all (jpOk true false)) jpY2 = true := by
  decide +kernel

theorem jpChk_Y2 : jpChk (fun m => (jpDs m).all (jpOk true false)) jpY2 = true :=
  jpChk_of jpId_Y2 jpAll_Y2

end QED.ThreeLoopE.SetEF3j
