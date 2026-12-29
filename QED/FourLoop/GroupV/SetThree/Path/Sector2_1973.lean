/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Sector2_1973Part1
public import QED.FourLoop.GroupV.SetThree.Path.Sector2_1973Part2
public import QED.FourLoop.GroupV.SetThree.Path.Sector2_1973Part3
public meta import QED.FourLoop.GroupV.Path.SectorText

/-!
# The sector with host 2, mask 1973 on the path of set 3

The tests of the data in `Sector2_1973Data.lean` together.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path


namespace QED.FourLoop.GroupV.SetThree.Path.Sector2_1973

/-- **The sector with host 2, mask 1973 passes its tests.** -/
theorem accepted : SectorTest Common.factors Common.templates Common.changes Common.zeroSectors params
    6 (numberAt laneTable) degZ degE relations sources storedLabels where
  params := params_ok
  shape := shape
  stored := stored
  groups := by
    refine forall_lt_step (f := fun g => _) ?_ group05
    refine forall_lt_step (f := fun g => _) ?_ group04
    refine forall_lt_step (f := fun g => _) ?_ group03
    refine forall_lt_step (f := fun g => _) ?_ group02
    refine forall_lt_step (f := fun g => _) ?_ group01
    refine forall_lt_step (f := fun g => _) ?_ group00
    exact forall_lt_zero _
  sources := meaning

end QED.FourLoop.GroupV.SetThree.Path.Sector2_1973

end
