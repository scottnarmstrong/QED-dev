/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowJoint
public import QED.FourLoop.LoopA.NumA.Row.Matrix
public import QED.FourLoop.LoopA.NumA.Row.Leg05
public import QED.FourLoop.LoopA.NumA.Row.Leg06

/-!
# The joint of the legs 5 and 6
-/

@[expose] public section

namespace QED.FourLoop.LoopA.NumA.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

/-- The differences of the two rows. -/
def hs5 : List (ℕ × ℕ) :=
  [(0, 511084935), (0, 11584422), (0, 530092350), (0, 43818183), (0, 33737580), (0, 271188630),
   (0, 3440697750), (0, 487905085), (0, 487905120), (0, 6349407750), (0, 54), (0, 789944400),
   (0, 206136744), (0, 487905165), (0, 625968000), (0, 163517130), (0, 454507200), (0, 688990050),
   (0, 3442446), (0, 683121600), (0, 5951373750), (0, 0), (0, 62937000), (0, 731846745),
   (0, 851336460), (0, 843775555), (0, 787583655), (0, 6818543550), (0, 3993761700),
   (0, 819585270), (0, 387885105), (0, 0), (0, 198550431), (0, 0), (0, 4280030415),
   (0, 1954896120), (0, 11284267950), (0, 119399423), (0, 1118644425), (0, 0), (0, 5776469928),
   (0, 1255853988), (0, 1019790), (0, 5674723560), (0, 234221400), (0, 422576998), (0, 0),
   (0, 4861555335), (0, 7137097135), (0, 77985236700), (0, 9984186225), (0, 1915721748),
   (0, 1891564974), (0, 36782189865), (0, 280876253), (0, 5982153750), (0, 1300727307),
   (0, 38578680)]

theorem joint5_test : jointTest 1 cs 7 256 9 1 0
    (finEnds leg5 leg6) hs5 = true := by
  decide +kernel

end

end QED.FourLoop.LoopA.NumA.Row
