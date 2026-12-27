/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CutA1.Data
public import QED.FourLoop.SetThree.Num.CutA1.Tree
public import QED.DimReg.GaussCert.CutSide
public import QED.FourLoop.SetThree.Num.Sectors

/-!
# The family `f3a` with the massive photon 1: vanishing labels of the left side

The labels of the bare density which vanish, and a check of the left side of the certificate.
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.GaussCert

namespace QED.FourLoop.SetThree.Num.CutA1

/-- The labels which vanish. -/
noncomputable def scaleless : List (Stp prob) := [
  (.zer ⟨⟨1, 2, [0, 1, 3, 4, 5], [6, 7, 8], [0, 0, 1], 1, [[0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0],
    [1, 0, 0, 0, 0, 0]]⟩, by decide +kernel⟩ [96208451445, 96208390005, 96209434470, 96208451430,
    96209500006, 96208389990, 96209438566, 96208455526, 96208447350, 96208385910, 96209434486,
    96207402870, 96208451446, 96209500022, 96208324470, 96207341430, 96208390006, 96209438582,
    96208455542, 96209434455, 96208451415, 96209430375, 96208447335, 96209368935, 96208385895,
    96209434471, 96207402855, 96208451431, 96208443255, 96209491831, 96208381815, 96209430391,
    96207398775, 96208447351, 96208320375, 96209368951, 96207337335, 96208385911, 96209434487,
    96206354295, 96207402871, 96208451447, 96209307511, 96208324471, 96207341431, 96206358391]),
  (.zer ⟨⟨1, 0, [1, 2, 5, 6, 7], [3, 4, 8], [1, 0, 0], 1, [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0]]⟩, by decide +kernel⟩ [96510306135, 96494577495, 96761964135, 96510305895,
    96778741351, 96494577255, 96763012711, 96511354471, 96509257575, 96493528935, 96241870695,
    96510306151, 96477800295, 96226142055, 96494577511, 96761963895, 96510305655, 96760915575,
    96509257335, 96745186935, 96493528695, 96761964151, 96241870455, 96510305911, 96778741367,
    96494577271, 96763012727, 96511354487, 96508209015, 96776644471, 96492480375, 96760915831,
    96240822135, 96509257591, 96476751735, 96745187191, 96225093495, 96493528951, 95973435255,
    96241870711, 96510306167, 96729458551, 96477800311, 96226142071, 96494577527, 95974483831]),
  (.zer ⟨⟨1, 0, [2, 4, 7], [1, 3, 5, 6, 8], [-1, 1, 0], -1, [[-1, 0, 0, 0], [1, 0, -1, 0], [0, -1,
    0, 0]]⟩, by decide +kernel⟩ [96475834215, 96744269671]),
  (.zer ⟨⟨1, 2, [0, 3, 6], [1, 4, 5, 7, 8], [0, -1, 1], 1, [[0, 1, 0, 0], [-1, 0, 0, 1], [1, 0, 0,
    0]]⟩, by decide +kernel⟩ [96240826215, 96240830311])]

/-- The left side of the certificate has labels in range. -/
theorem target_ok : tgOk (prob.sec 1).N (cutSide target) = true :=
  tgOk_cutSide (by decide +kernel)

end QED.FourLoop.SetThree.Num.CutA1
