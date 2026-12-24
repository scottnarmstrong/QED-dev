/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jDomPoly

/-!
# Kernel check for the forest sum of f3j: the piece without a difference

The kernel recomputes the numerator `jpY4` from the table of f3j, checks the factorisation of the
powers of `1 - y`, and checks the exponent condition `jpOk` for every monomial that occurs in the
bound of this piece. This is the largest of the four checks; most of its cost is the numerator.
-/

public section

namespace QED.ThreeLoopE.SetEF3j

theorem jpChk_Y4 : jpChk (jpOk false false) jpY4 = true := by
  decide +kernel

end QED.ThreeLoopE.SetEF3j
