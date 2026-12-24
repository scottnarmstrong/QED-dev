/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BH10Gt
public import QED.ThreeLoopE.SetEI1BInfLtCVal
import QED.ThreeLoopE.SetEI1BLimHGt
import QED.ThreeLoopE.SetEI1BLimLt
import QED.ThreeLoopE.SetEI1BLimPhiGtVal

/-!
# `H10`: the change of the cut

`i1H10` is `I1H10` for the tables `i1TabWB2` and `i1TabCorr`, without further hypotheses.
`i1H10_of_corners` is the step before: `I1H10` from the limits at the origin and at `w = ∞` in the
two charts.
-/

public section

namespace QED.ThreeLoopE

/-- **The change of the cut**, conditionally on the four limits at the corners. -/
theorem i1H10_of_corners (h1 : I1BGtLimH) (h2 : I1BGtLimPhi) (h3 : I1BLtLimH)
    (h4 : I1BLtLimPhi) : I1H10 i1TabWB2 i1TabCorr :=
  i1BH10_of_halves (i1BH10Gt_of_limits h1 h2) (i1BH10Lt_of_corners h3 h4)

/-- **The change of the cut**: `I1H10` for the tables `i1TabWB2` and `i1TabCorr`. -/
theorem i1H10 : I1H10 i1TabWB2 i1TabCorr :=
  i1H10_of_corners i1BGt_limH i1BGt_limPhi i1BLt_limH i1BLt_limPhi

end QED.ThreeLoopE
