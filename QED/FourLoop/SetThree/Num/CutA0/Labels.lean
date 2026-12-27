/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CutA0.Data
public import QED.FourLoop.SetThree.Num.CutA0.Tree
public import QED.DimReg.GaussCert.CutSide
public import QED.FourLoop.SetThree.Num.Sectors

/-!
# The family `f3a` with the massive photon 0: vanishing labels of the left side

The labels of the bare density which vanish, and a check of the left side of the certificate.
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.GaussCert

namespace QED.FourLoop.SetThree.Num.CutA0

/-- The labels which vanish. -/
noncomputable def scaleless : List (Stp prob) := [
  (.zer ⟨⟨0, 2, [0, 1, 3, 4, 5], [6, 7, 8], [0, 0, 1], 1, [[0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0],
    [1, 0, 0, 0, 0, 0]]⟩, by decide +kernel⟩ [27488974709, 27488913269, 27489957734, 27488974694,
    27490023270, 27488913254, 27489961830, 27488978790, 27488970614, 27488909174, 27489957750,
    27487926134, 27488974710, 27488847734, 27487864694, 27488913270, 27489957719, 27488974679,
    27489953639, 27488970599, 27489892199, 27488909159, 27489957735, 27487926119, 27488974695,
    27490023271, 27488913255, 27489961831, 27488978791, 27488966519, 27490015095, 27488905079,
    27489953655, 27487922039, 27488970615, 27488843639, 27489892215, 27487860599, 27488909175,
    27489957751, 27486877559, 27487926135, 27488974711, 27489830775, 27488847735, 27487864695,
    27488913271, 27486881655]),
  (.zer ⟨⟨0, 1, [2, 4, 7], [0, 3, 5, 6, 8], [-1, 1, 0], 1, [[-1, 0, 1, 0], [1, 0, 0, 0], [0, 1, 0,
    0]]⟩, by decide +kernel⟩ [27756357494, 28024792950]),
  (.zer ⟨⟨0, 1, [0, 2, 3, 7], [4, 5, 6, 8], [0, -1, 0], -1, [[0, -1, 0, 0, 0], [-1, 0, 0, 0, 0],
    [0, 0, -1, 0, 0]]⟩, by decide +kernel⟩ [27756234614, 28024665719, 27756230519, 28024665975,
    27756234615]),
  (.zer ⟨⟨0, 2, [0, 3, 6], [1, 4, 5, 7, 8], [0, -1, 1], 1, [[0, 1, 0, 0], [-1, 0, 0, 1], [1, 0, 0,
    0]]⟩, by decide +kernel⟩ [27521349479, 27521353575]),
  (.zer ⟨⟨0, 1, [0, 3, 6], [2, 4, 5, 7, 8], [0, -1, 1], -1, [[0, -1, 0, 0], [-1, 0, 0, 0], [1, 0,
    0, -1]]⟩, by decide +kernel⟩ [27521349239, 27521353335])]

/-- The left side of the certificate has labels in range. -/
theorem target_ok : tgOk (prob.sec 0).N (cutSide target) = true :=
  tgOk_cutSide (by decide +kernel)

end QED.FourLoop.SetThree.Num.CutA0
