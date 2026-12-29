/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Sector3_1980Part1
public import QED.FourLoop.GroupV.SetThree.Path.Sector3_1980Part2
public import QED.FourLoop.GroupV.SetThree.Path.Sector3_1980Part3
public import QED.FourLoop.GroupV.SetThree.Path.Sector3_1980Part4
public import QED.FourLoop.GroupV.SetThree.Path.Sector3_1980Part5
public import QED.FourLoop.GroupV.SetThree.Path.Sector3_1980Part6
public import QED.FourLoop.GroupV.SetThree.Path.Sector3_1980Part7
public import QED.FourLoop.GroupV.SetThree.Path.Sector3_1980Part8
public import QED.FourLoop.GroupV.SetThree.Path.Sector3_1980Part9
public import QED.FourLoop.GroupV.SetThree.Path.Sector3_1980Part10
public import QED.FourLoop.GroupV.SetThree.Path.Sector3_1980Part11
public import QED.FourLoop.GroupV.SetThree.Path.Sector3_1980Part12
public meta import QED.FourLoop.GroupV.Path.SectorText

/-!
# The sector with host 3, mask 1980 on the path of set 3

The tests of the data in `Sector3_1980Data.lean` together.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path


namespace QED.FourLoop.GroupV.SetThree.Path.Sector3_1980

/-- **The sector with host 3, mask 1980 passes its tests.** -/
theorem accepted : SectorTest Common.factors Common.templates Common.changes Common.zeroSectors params
    23 (numberAt laneTable) degZ degE relations sources storedLabels where
  params := params_ok
  shape := shape
  stored := stored
  groups := by
    refine forall_lt_step (f := fun g => _) ?_ group22
    refine forall_lt_step (f := fun g => _) ?_ group21
    refine forall_lt_step (f := fun g => _) ?_ group20
    refine forall_lt_step (f := fun g => _) ?_ group19
    refine forall_lt_step (f := fun g => _) ?_ group18
    refine forall_lt_step (f := fun g => _) ?_ group17
    refine forall_lt_step (f := fun g => _) ?_ group16
    refine forall_lt_step (f := fun g => _) ?_ group15
    refine forall_lt_step (f := fun g => _) ?_ group14
    refine forall_lt_step (f := fun g => _) ?_ group13
    refine forall_lt_step (f := fun g => _) ?_ group12
    refine forall_lt_step (f := fun g => _) ?_ group11
    refine forall_lt_step (f := fun g => _) ?_ group10
    refine forall_lt_step (f := fun g => _) ?_ group09
    refine forall_lt_step (f := fun g => _) ?_ group08
    refine forall_lt_step (f := fun g => _) ?_ group07
    refine forall_lt_step (f := fun g => _) ?_ group06
    refine forall_lt_step (f := fun g => _) ?_ group05
    refine forall_lt_step (f := fun g => _) ?_ group04
    refine forall_lt_step (f := fun g => _) ?_ group03
    refine forall_lt_step (f := fun g => _) ?_ group02
    refine forall_lt_step (f := fun g => _) ?_ group01
    refine forall_lt_step (f := fun g => _) ?_ group00
    exact forall_lt_zero _
  sources := meaning

end QED.FourLoop.GroupV.SetThree.Path.Sector3_1980

end
