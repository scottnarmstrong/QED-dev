/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CutD0.Labels
public import QED.FourLoop.SetThree.Num.FamilyD

/-!
# The family `f3d` with the massive photon 0: the left side

The labels of the bare density are the combination `target` of the certificate, up to labels which
vanish.
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.GaussCert

namespace QED.FourLoop.SetThree.Num.CutD0

/-- The labels of the density give the left side of the certificate. -/
theorem density_ok : checkT 48 8 1 labelTree (topD 0) [(0, 0, 1)] (tgtD 0)
    (tgLabels 9 (cutSide target)) scaleless = true := by
  rw [← sideK_eq (b := 618475290624) (by norm_num)]
  decide +kernel

end QED.FourLoop.SetThree.Num.CutD0
