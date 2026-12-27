/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CutD2.Data
public import QED.FourLoop.SetThree.Num.CutD2.Tree
public import QED.DimReg.GaussCert.CutSide
public import QED.FourLoop.SetThree.Num.Sectors

/-!
# The family `f3d` with the massive photon 2: vanishing labels of the left side

The labels of the bare density which vanish, and a check of the left side of the certificate.
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.GaussCert

namespace QED.FourLoop.SetThree.Num.CutD2

/-- The labels which vanish. -/
noncomputable def scaleless : List (Stp prob) := [
  (.zer ⟨⟨11, 1, [2, 4, 5], [0, 3, 6, 7, 8], [-1, 1, 0], 1, [[-1, 0, 1, 0], [1, 0, 0, 0], [0, 1,
    0, 0]]⟩, by decide +kernel⟩ [783404197750, 783403214710, 783404263286]),
  (.zer ⟨⟨11, 0, [1, 2, 6, 7], [3, 4, 5, 8], [1, 0, 0], 1, [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0,
    0, 1, 0, 0]]⟩, by decide +kernel⟩ [783955683175, 783687247735, 783955683191, 779409057655,
    783704024951]),
  (.zer ⟨⟨11, 0, [2, 4, 5], [1, 3, 6, 7, 8], [-1, 1, 0], -1, [[-1, 0, 0, 0], [1, 0, -1, 0], [0,
    -1, 0, 0]]⟩, by decide +kernel⟩ [783404197735, 783403214695, 783404263271]),
  (.zer ⟨⟨11, 0, [1, 5, 7], [2, 3, 4, 6, 8], [1, 0, -1], 1, [[1, 0, 0, 0], [0, 1, 0, 0], [-1, -1,
    1, 0]]⟩, by decide +kernel⟩ [783672567415, 783941002871])]

/-- The left side of the certificate has labels in range. -/
theorem target_ok : tgOk (prob.sec 11).N (cutSide target) = true :=
  tgOk_cutSide (by decide +kernel)

end QED.FourLoop.SetThree.Num.CutD2
