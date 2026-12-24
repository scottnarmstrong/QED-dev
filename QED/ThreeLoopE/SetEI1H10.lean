/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BH10Gt
public import QED.ThreeLoopE.SetEI1BInfLtCVal

/-!
# `H10` from the four limits at the corners

`i1H10_of_corners` is `I1H10` for the tables `i1TabWB2` and `i1TabCorr`, **under four hypotheses
that are not proved in this file**: the limits at the origin and at `w = ∞` in the two charts.
-/

public section

namespace QED.ThreeLoopE

/-- **The change of the cut**, conditionally on the four limits at the corners. -/
theorem i1H10_of_corners (h1 : I1BGtLimH) (h2 : I1BGtLimPhi) (h3 : I1BLtLimH)
    (h4 : I1BLtLimPhi) : I1H10 i1TabWB2 i1TabCorr :=
  i1BH10_of_halves (i1BH10Gt_of_limits h1 h2) (i1BH10Lt_of_corners h3 h4)

end QED.ThreeLoopE
