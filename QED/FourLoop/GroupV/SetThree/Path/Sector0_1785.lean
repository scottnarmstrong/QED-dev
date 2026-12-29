/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Sector0_1785Part1
public import QED.FourLoop.GroupV.SetThree.Path.Sector0_1785Part2
public import QED.FourLoop.GroupV.SetThree.Path.Sector0_1785Part3
public import QED.FourLoop.GroupV.SetThree.Path.Sector0_1785Part4
public import QED.FourLoop.GroupV.SetThree.Path.Sector0_1785Part5
public meta import QED.FourLoop.GroupV.Path.SectorText

/-!
# The sector with host 0, mask 1785 on the path of set 3

The tests of the data in `Sector0_1785Data.lean` together.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path


namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_1785

/-- **The sector with host 0, mask 1785 passes its tests.** -/
theorem accepted : SectorTest Common.factors Common.templates Common.changes Common.zeroSectors params
    15 (numberAt laneTable) degZ degE relations sources storedLabels where
  params := params_ok
  shape := shape
  stored := stored
  groups := by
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

end QED.FourLoop.GroupV.SetThree.Path.Sector0_1785

end
