/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CutC0.Data
public import QED.FourLoop.SetThree.Num.CutC0.Tree
public import QED.DimReg.GaussCert.CutSide
public import QED.FourLoop.SetThree.Num.Sectors

/-!
# The family `f3c` with the massive photon 0: vanishing labels of the left side

The labels of the bare density which vanish, and a check of the left side of the certificate.
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.GaussCert

namespace QED.FourLoop.SetThree.Num.CutC0

/-- The labels which vanish. -/
noncomputable def scaleless : List (Stp prob) := [
  (.zer ⟨⟨6, 2, [0, 3, 5, 6], [1, 4, 7, 8], [0, -1, 1], 1, [[0, 1, 0, 0, 0], [-1, -1, 0, 1, 0],
    [1, 0, 0, 0, 0]]⟩, by decide +kernel⟩ [439839258470, 439823529830, 439840307046, 439822485350,
    439839262566, 439823533926, 439839258455, 439823529815, 439840307031, 439839262551,
    439823533911, 439839254375, 439823525735, 439840302951, 439839192935, 439823464295,
    439840241511, 439838209895, 439822481255, 439570823015, 435544291175, 439839258471,
    439806752615, 439555094375, 435528562535, 439823529831, 439571871591, 435545339751,
    439840307047, 439839197031, 439823468391, 439838213991, 439822485351, 439570827111,
    435544295271, 439839262567, 439806756711, 439555098471, 435528566631, 439823533927]),
  (.zer ⟨⟨6, 1, [0, 3, 5, 6], [2, 4, 7, 8], [0, -1, 1], -1, [[0, -1, 0, 0, 0], [-1, 0, 0, 0, 0],
    [1, 1, 0, -1, 0]]⟩, by decide +kernel⟩ [439839258230, 439823529590, 439840306806,
    439822485110, 439839262326, 439823533686, 439839258215, 439823529575, 439840306791,
    439839262311, 439823533671, 439839257975, 439823529335, 439839254135, 439823525495,
    439840302711, 439839192695, 439823464055, 439838209655, 439822481015, 439570822775,
    435544290935, 439839258231, 439806752375, 439555094135, 435528562295, 439823529591,
    435545339511, 439840306807, 439838213751, 439822485111, 435544295031, 439839262327,
    439806756471, 435528566391, 439823533687]),
  (.zer ⟨⟨6, 0, [1, 2, 6, 7], [0, 3, 4, 5, 8], [1, 0, 0], 1, [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0],
    [0, 0, 1, 0, 0]]⟩, by decide +kernel⟩ [440106641270, 440375076726]),
  (.zer ⟨⟨6, 1, [0, 2, 3, 7], [4, 5, 6, 8], [0, -1, 0], -1, [[0, -1, 0, 0, 0], [-1, 0, 0, 0, 0],
    [0, 0, -1, 0, 0]]⟩, by decide +kernel⟩ [440073095030, 440341530486, 440341530471,
    440341526135, 440341530231, 440073090935, 440341526391, 440341464951, 440340481911,
    440324753271, 440073095031, 436046563191, 440341530487]),
  (.zer ⟨⟨6, 2, [0, 1, 3, 4], [5, 6, 7, 8], [0, 0, 1], 1, [[0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [1,
    0, 0, 0, 0]]⟩, by decide +kernel⟩ [439804725110, 439804721015, 435509819255, 439804786551,
    439804725111])]

/-- The left side of the certificate has labels in range. -/
theorem target_ok : tgOk (prob.sec 6).N (cutSide target) = true :=
  tgOk_cutSide (by decide +kernel)

end QED.FourLoop.SetThree.Num.CutC0
