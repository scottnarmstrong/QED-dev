/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Sector1_957Part1
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_957Part2
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_957Part3
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_957Part4
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_957Part5
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_957Part6
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_957Part7
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_957Part8
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_957Part9
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_957Part10
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_957Part11
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_957Part12
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_957Part13
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_957Part14
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_957Part15
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_957Part16
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_957Part17
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_957Part18
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_957Part19
public meta import QED.FourLoop.GroupV.Path.SectorText

/-!
# The sector with host 1, mask 957 on the path of set 3

The tests of the data in `Sector1_957Data.lean` together.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path


namespace QED.FourLoop.GroupV.SetThree.Path.Sector1_957

/-- **The sector with host 1, mask 957 passes its tests.** -/
theorem accepted : SectorTest Common.factors Common.templates Common.changes Common.zeroSectors params
    28 (numberAt laneTable) degZ degE relations sources storedLabels where
  params := params_ok
  shape := shape
  stored := stored
  groups := by
    refine forall_lt_step (f := fun g => _) ?_ group27
    refine forall_lt_step (f := fun g => _) ?_ group26
    refine forall_lt_step (f := fun g => _) ?_ group25
    refine forall_lt_step (f := fun g => _) ?_ group24
    refine forall_lt_step (f := fun g => _) ?_ group23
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

end QED.FourLoop.GroupV.SetThree.Path.Sector1_957

end
