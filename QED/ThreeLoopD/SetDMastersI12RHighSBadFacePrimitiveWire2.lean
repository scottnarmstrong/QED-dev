/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadFaceHpl
public import QED.ThreeLoopD.SetDMastersI12RHighSBadFacePrimitive2

/-!
# Set (d), master I₁₂: second face coefficient has a rational HPL primitive

The generated rational density agrees with the exact Taylor density
on the integration interval.
-/

public section

open Set QED.Polylog.HPL

namespace QED.ThreeLoopD

private theorem i12HSBadFaceDensity2Terms_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadHplEval i12HSBadFaceDensity2Terms x =
      i12HSBadHplEval (i12HSBadFaceDensityTerms 2) x := by
  apply i12HSBadHplEval_eq_of_normal 0 2 0 _ _ ?_ ?_ ?_ hx
  · decide +kernel
  · decide +kernel
  · apply i12HSBadHplNormal_eq_of_check
    decide +kernel

/-- The antiderivative of the real second-order face density. -/
theorem hasDerivAt_i12HSBadFacePrimitive2_density {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i12HSBadHplEval i12HSBadFacePrimitive2Terms) (i12HSBadFaceScaleDensity 2 x) x :=
  (hasDerivAt_i12HSBadFacePrimitive2 hx).congr_deriv
    ((i12HSBadFaceDensity2Terms_eq hx).trans (i12HSBadFaceDensityTerms_eval 2 hx))

end QED.ThreeLoopD
