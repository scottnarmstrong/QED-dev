/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelLiftedMargin

/-! # The lifted margin on the critical set (d) ray -/

public section

open QED.ChainProof.SetDWard

namespace QED.ChainProof.SetDModel

private theorem lifted_critical_false :
    sdModelLiftedRayCheck (sdCertifiedSoftRay false 8) = true := by decide +kernel

private theorem lifted_critical_true :
    sdModelLiftedRayCheck (sdCertifiedSoftRay true 8) = true := by decide +kernel

/-- Both orientations have a positive lifted angular margin on the ray
where the centered parity of the original closed word matters. -/
theorem sdModel_liftedCriticalRayCheck (o : Bool) :
    sdModelLiftedRayCheck (sdCertifiedSoftRay o 8) = true := by
  cases o
  · exact lifted_critical_false
  · exact lifted_critical_true

end QED.ChainProof.SetDModel
