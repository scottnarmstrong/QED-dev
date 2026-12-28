/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.LineValue
public import QED.FourLoop.LoopD.Traces.Target
public import QED.FourLoop.LoopD.Traces.Run0_0
public import QED.FourLoop.LoopD.Traces.Run0_1
public import QED.FourLoop.LoopD.Traces.Run0_2
public import QED.FourLoop.LoopD.Traces.Run0_3
public import QED.FourLoop.LoopD.Traces.Run0_4
public import QED.FourLoop.LoopD.Traces.Run0_5

/-!
# The sums of the lists of group IV(d): the family 0

For each group of labels the sum of the lists of all runs is the target.

This file was written by a program.
-/

set_option linter.style.longLine false

@[expose] public section

noncomputable section

open QED.FourLoop.TraceKernel QED.FourLoop.TraceModel

namespace QED.FourLoop.LoopD.Traces.Groups

/-- The group 0 with its lists. -/
def piece0 : Piece where
  fam := 0
  goal := Target.goal0
  lists := .cons Run0_0.g0 <| .cons Run0_1.g0 <| .cons Run0_2.g0 <| .cons Run0_3.g0 <| .cons Run0_4.g0 <| .cons Run0_5.g0 <| .nil

/-- The sum of the lists of the group 0 is its target. -/
theorem ok0 : piece0.Ok 8 := by
  unfold Piece.Ok
  decide +kernel

/-- The group 1 with its lists. -/
def piece1 : Piece where
  fam := 0
  goal := Target.goal1
  lists := .cons Run0_0.g1 <| .cons Run0_1.g1 <| .cons Run0_2.g1 <| .cons Run0_3.g1 <| .cons Run0_4.g1 <| .cons Run0_5.g1 <| .nil

/-- The sum of the lists of the group 1 is its target. -/
theorem ok1 : piece1.Ok 8 := by
  unfold Piece.Ok
  decide +kernel

/-- The group 2 with its lists. -/
def piece2 : Piece where
  fam := 0
  goal := Target.goal2
  lists := .cons Run0_0.g2 <| .cons Run0_1.g2 <| .cons Run0_2.g2 <| .cons Run0_3.g2 <| .cons Run0_4.g2 <| .cons Run0_5.g2 <| .nil

/-- The sum of the lists of the group 2 is its target. -/
theorem ok2 : piece2.Ok 8 := by
  unfold Piece.Ok
  decide +kernel

/-- The group 3 with its lists. -/
def piece3 : Piece where
  fam := 0
  goal := Target.goal3
  lists := .cons Run0_0.g3 <| .cons Run0_1.g3 <| .cons Run0_2.g3 <| .cons Run0_3.g3 <| .cons Run0_4.g3 <| .cons Run0_5.g3 <| .nil

/-- The sum of the lists of the group 3 is its target. -/
theorem ok3 : piece3.Ok 8 := by
  unfold Piece.Ok
  decide +kernel

/-- The group 4 with its lists. -/
def piece4 : Piece where
  fam := 0
  goal := Target.goal4
  lists := .cons Run0_0.g4 <| .cons Run0_1.g4 <| .cons Run0_2.g4 <| .cons Run0_3.g4 <| .cons Run0_4.g4 <| .cons Run0_5.g4 <| .nil

/-- The sum of the lists of the group 4 is its target. -/
theorem ok4 : piece4.Ok 8 := by
  unfold Piece.Ok
  decide +kernel

end QED.FourLoop.LoopD.Traces.Groups

end

end
