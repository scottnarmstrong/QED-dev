/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CutD1.Labels
public import QED.FourLoop.SetThree.Num.FamilyD

/-!
# The family `f3d` with the massive photon 1: the left side

The labels of the bare density are the combination `target` of the certificate, up to labels which
vanish.
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.GaussCert

namespace QED.FourLoop.SetThree.Num.CutD1

/-- The labels of the density give the left side of the certificate. -/
theorem density_ok : checkT 48 8 1 labelTree (topD 1) [(0, 0, 1)] (tgtD 1)
    (tgLabels 10 (cutSide target)) scaleless = true := by
  rw [← sideK_eq (b := 687194767360) (by norm_num)]
  decide +kernel

end QED.FourLoop.SetThree.Num.CutD1
