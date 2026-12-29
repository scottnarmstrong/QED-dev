/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1973Part1
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1973Part2
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1973Part3
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1973Part4
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1973Part5
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1973Part6
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1973Part7
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1973Part8
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1973Part9
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1973Part10
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1973Part11
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1973Part12
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1973Part13
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1973Part14
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1973Part15
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1973Part16
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1973Part17
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1973Part18
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1973Part19
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1973Part20
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1973Part21
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1973Part22
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1973Part23
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1973Part24
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1973Part25
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1973Part26
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1973Part27
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1973Part28
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1973Part29
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1973Part30
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1973Part31
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1973Part32
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1973Part33
public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1973Part34
public meta import QED.FourLoop.GroupV.Path.SectorText

/-!
# The sector with host 1, mask 1973 on the path of set 3

The tests of the data in `Sector1_1973Data.lean` together.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path


namespace QED.FourLoop.GroupV.SetThree.Path.Sector1_1973

/-- **The sector with host 1, mask 1973 passes its tests.** -/
theorem accepted : SectorTest Common.factors Common.templates Common.changes Common.zeroSectors params
    37 (numberAt laneTable) degZ degE relations sources storedLabels where
  params := params_ok
  shape := shape
  stored := stored
  groups := by
    refine forall_lt_step (f := fun g => _) ?_ group36
    refine forall_lt_step (f := fun g => _) ?_ group35
    refine forall_lt_step (f := fun g => _) ?_ group34
    refine forall_lt_step (f := fun g => _) ?_ group33
    refine forall_lt_step (f := fun g => _) ?_ group32
    refine forall_lt_step (f := fun g => _) ?_ group31
    refine forall_lt_step (f := fun g => _) ?_ group30
    refine forall_lt_step (f := fun g => _) ?_ group29
    refine forall_lt_step (f := fun g => _) ?_ group28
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

end QED.FourLoop.GroupV.SetThree.Path.Sector1_1973

end
