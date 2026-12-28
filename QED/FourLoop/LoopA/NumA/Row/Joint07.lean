/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowJoint
public import QED.FourLoop.LoopA.NumA.Row.Matrix
public import QED.FourLoop.LoopA.NumA.Row.Leg07
public import QED.FourLoop.LoopA.NumA.Row.Leg08

/-!
# The joint of the legs 7 and 8
-/

@[expose] public section

namespace QED.FourLoop.LoopA.NumA.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

/-- The differences of the two rows. -/
def hs7 : List (ℕ × ℕ) :=
  [(0, 1286976240), (0, 6275588), (0, 1982610432), (0, 778378480), (0, 56734128), (0, 309972960),
   (0, 1471979520), (0, 1274339133), (0, 1274339110), (0, 640863083520), (0, 110), (0, 5795919360),
   (0, 583532800), (0, 1274339264), (0, 40307984640), (0, 1224210240), (0, 891760320),
   (0, 1825338240), (0, 12335488), (0, 1876564800), (0, 543988431360), (0, 0), (0, 35565868800),
   (0, 1915246080), (0, 1144174680), (0, 978371364), (0, 2798651592), (0, 47816334720),
   (0, 49426835040), (0, 1383639840), (0, 1713371616), (0, 0), (0, 104237760), (0, 0),
   (0, 5265492012), (0, 1893955932), (0, 39549936096), (0, 1204581377), (0, 4452790320), (0, 0),
   (0, 13697291300), (0, 3374801540), (0, 10524096), (0, 16617606192), (0, 225577440),
   (0, 1514603530), (0, 0), (0, 4900351896), (0, 7176747372), (0, 270725032512), (0, 8879101308),
   (0, 2598904462), (0, 1815092818), (0, 45671276772), (0, 2290885916), (0, 1981011384),
   (0, 1377103075), (0, 3725948160)]

theorem joint7_test : jointTest 1 cs 7 256 22 1 0
    (finEnds leg7 leg8) hs7 = true := by
  decide +kernel

end

end QED.FourLoop.LoopA.NumA.Row
