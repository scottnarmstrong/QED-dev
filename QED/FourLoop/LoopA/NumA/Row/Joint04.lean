/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowJoint
public import QED.FourLoop.LoopA.NumA.Row.Matrix
public import QED.FourLoop.LoopA.NumA.Row.Leg04
public import QED.FourLoop.LoopA.NumA.Row.Leg05

/-!
# The joint of the legs 4 and 5
-/

@[expose] public section

namespace QED.FourLoop.LoopA.NumA.Row

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

noncomputable section

/-- The differences of the two rows. -/
def hs4 : List (ℕ × ℕ) :=
  [(0, 467645), (0, 34050), (0, 273840), (0, 223390), (0, 44850), (0, 439620), (0, 12262407750),
   (0, 397982), (0, 397260), (0, 179907750), (0, 95), (0, 270371061000), (0, 47724040),
   (0, 398480), (0, 88663500), (0, 161111711700), (0, 160571768400), (0, 872370450), (0, 56195),
   (0, 572925600), (0, 144729000), (0, 0), (0, 195355575), (0, 247214250), (0, 8518260),
   (0, 1240057), (0, 472374675), (0, 109571400), (0, 235988750), (0, 1124820090), (0, 297828450),
   (0, 540), (0, 518035), (0, 3675), (0, 114591125), (0, 236525160), (0, 600475200), (0, 47599826),
   (0, 337800), (0, 0), (0, 2670360), (0, 1794450), (0, 209450), (0, 101220), (0, 6629587830),
   (0, 148704), (0, 0), (0, 486759640), (0, 11389417), (0, 6409844100), (0, 1624719530),
   (0, 758853585), (0, 942155595), (0, 8320534805), (0, 34500567), (0, 29837170), (0, 1890313),
   (0, 36571500)]

theorem joint4_test : jointTest 1 cs 7 256 5 1 0
    (finEnds leg4 leg5) hs4 = true := by
  decide +kernel

end

end QED.FourLoop.LoopA.NumA.Row
