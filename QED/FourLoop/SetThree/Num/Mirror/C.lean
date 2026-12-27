/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Mirror
public import QED.FourLoop.SetThree.Num.Bare
public import QED.FourLoop.SetThree.Num.Mirror.CTree1
public import QED.FourLoop.SetThree.Num.Mirror.CTree2

/-!
# The mirror image of `f3c` with the massive photon 2

The exchange of the momenta of the photons 0 and 2 reverses the electron line of `f3c`. The
bare density with the massive photon 2 has the same value as the one with the massive photon 0
(`bareVal_mirror`).
-/

@[expose] public section

open QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.MirrorC

/-- The exchange of the momenta, from the sector 8 to the sector 6. -/
def route : Route where
  k := 8
  k' := 6
  es := [.kept 2, .kept 1, .kept 0, .kept 7, .kept 6, .kept 5, .kept 4, .kept 3, .lin ⟨[(0, -1),
    (2, 1), (3, 1), (4, -1), (6, 1), (7, -1), (8, 1)], 0, 0, 1⟩]
  src := [2, 1, 0, 7, 6, 5, 4, 3]
  A := [[0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1]]
  B := [[0, 0, 1], [0, 1, 0], [1, 0, 0]]
  pul := [([0, 0, 1, 0], [0, 0, 1, 0]), ([0, 1, 0, 0], [0, 1, 0, 0]), ([1, 0, 0, 0], [1, 0, 0,
    0]), ([0, 0, 1, 1], [0, 0, 1, 1]), ([0, 1, 1, 1], [0, 1, 1, 1]), ([1, 1, 1, 1], [1, 1, 1, 1]),
    ([1, 1, 0, 1], [1, 1, 0, 1]), ([1, 0, 0, 1], [1, 0, 0, 1]), ([0, 1, 1, 0], [0, 1, 1, 0])]

theorem route_ok : route.ok prob = true := by decide +kernel

theorem tops_ok : route.tops prob (topC 2) (topC 0) = true := by decide +kernel

theorem forms_ok : ((tgtC 2).all fun u => formsIn prob route.k u.2) = true := by
  decide +kernel

/-- The tree of the labels. -/
def labelTree : T := .nd 439839262327 (.nd 435812730727 (.nd 435527640950 (labelTree1)
  (labelTree2)) (.nd 439554115447 (labelTree3) (labelTree4))) (.nd 440107632247 (.nd 440090002807
  (labelTree5) (labelTree6)) (.nd 440357316215 (labelTree7) (labelTree8)))

/-- The labels of the two densities agree after the change of the momenta. -/
theorem labels_ok : checkT 48 8 1 labelTree (topC 0) [(0, 0, 1)]
    (route.pullT (tgtC 2) ++ negT (tgtC 0)) [] ([] : List (Stp prob)) = true := by
  decide +kernel

/-- **The bare density with the massive photon 2 has the value of its mirror image.** -/
theorem bareVal_mirror {d T : ℝ} (hd : 0 < d) (hd' : Irr d) (hT : 0 < T) :
    bareVal d T 2 2 = bareVal d T 2 0 :=
  route.sum_eq (good hd hd' hT) route_ok (topC_sec 2) (topC_sec 0) tops_ok forms_ok
    labels_ok

end QED.FourLoop.SetThree.Num.MirrorC
