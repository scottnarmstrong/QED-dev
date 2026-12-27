/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CutD0.Data
public import QED.FourLoop.SetThree.Num.CutD0.Tree
public import QED.DimReg.GaussCert.CutSide
public import QED.FourLoop.SetThree.Num.Sectors

/-!
# The family `f3d` with the massive photon 0: vanishing labels of the left side

The labels of the bare density which vanish, and a check of the left side of the certificate.
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.GaussCert

namespace QED.FourLoop.SetThree.Num.CutD0

/-- The labels which vanish. -/
noncomputable def scaleless : List (Stp prob) := [
  (.zer ⟨⟨9, 2, [0, 1, 3, 4, 7], [5, 6, 8], [0, 0, 1], 1, [[0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0],
    [1, 0, 0, 0, 0, 0]]⟩, by decide +kernel⟩ [646231652213, 646231590773, 646500022118,
    646231652198, 646500087654, 646231590758, 646500026214, 646231656294, 646231648118,
    646231586678, 645963216758, 646231652214, 646231525238, 645963155318, 646231590774,
    646500022103, 646231652183, 646500018023, 646231648103, 646499956583, 646231586663,
    646500022119, 645963216743, 646231652199, 646500087655, 646231590759, 646500026215,
    646231656295, 646231644023, 646500079479, 646231582583, 646500018039, 645963212663,
    646231648119, 646231521143, 646499956599, 645963151223, 646231586679, 645694781303,
    645963216759, 646231652215, 646499895159, 646231525239, 645963155319, 646231590775,
    645694785399]),
  (.zer ⟨⟨9, 2, [1, 5, 7], [0, 3, 4, 6, 8], [1, 0, -1], -1, [[1, 1, -1, 0], [0, -1, 0, 0], [-1, 0,
    0, 0]]⟩, by decide +kernel⟩ [646233614198, 646502049654]),
  (.zer ⟨⟨9, 1, [2, 4, 5], [0, 3, 6, 7, 8], [-1, 1, 0], 1, [[-1, 0, 1, 0], [1, 0, 0, 0], [0, 1, 0,
    0]]⟩, by decide +kernel⟩ [645965244278, 645964261238, 645965309814])]

/-- The left side of the certificate has labels in range. -/
theorem target_ok : tgOk (prob.sec 9).N (cutSide target) = true :=
  tgOk_cutSide (by decide +kernel)

end QED.FourLoop.SetThree.Num.CutD0
