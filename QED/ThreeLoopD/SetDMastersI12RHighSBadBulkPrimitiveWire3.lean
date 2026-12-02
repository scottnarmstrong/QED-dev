/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkDensityCertificate3
public import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkPrimitive3

/-!
# Set (d), master I₁₂: order-3 bulk primitive of the actual Taylor density

The certified partial fractions and the collected bulk Taylor density
give the same derivative throughout the integration interval.
-/

public section

open Set QED.Polylog.HPL

namespace QED.ThreeLoopD

/-- Antiderivative of the bulk Taylor density on the open scale interval. -/
theorem hasDerivAt_i12HSBadBulkPrimitive3_density {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i12HSBadHplEval i12HSBadBulkPrimitive3Terms)
      (i12HSBadBulkScaleDensity 3 x) x :=
  (hasDerivAt_i12HSBadBulkPrimitive3 hx).congr_deriv
    ((i12HSBadBulkDensity3Terms_eq hx).trans (i12HSBadBulkCompactDensity_eval (by decide) hx))

end QED.ThreeLoopD
