/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.LineValue
public import QED.FourLoop.LoopD.Traces.Target
public import QED.FourLoop.LoopD.Traces.Run1_0
public import QED.FourLoop.LoopD.Traces.Run1_1
public import QED.FourLoop.LoopD.Traces.Run1_2
public import QED.FourLoop.LoopD.Traces.Run1_3
public import QED.FourLoop.LoopD.Traces.Run1_4
public import QED.FourLoop.LoopD.Traces.Run1_5
public import QED.FourLoop.LoopD.Traces.Run1_6

/-!
# The sums of the lists of group IV(d): the family 1

For each group of labels the sum of the lists of all runs is the target.

This file was written by a program.
-/

set_option linter.style.longLine false

@[expose] public section

noncomputable section

open QED.FourLoop.TraceKernel QED.FourLoop.TraceModel

namespace QED.FourLoop.LoopD.Traces.Groups

/-- The group 5 with its lists. -/
def piece5 : Piece where
  fam := 1
  goal := Target.goal5
  lists := .cons Run1_0.g5 <| .cons Run1_1.g5 <| .cons Run1_2.g5 <| .cons Run1_3.g5 <| .cons Run1_4.g5 <| .cons Run1_5.g5 <| .cons Run1_6.g5 <| .nil

/-- The sum of the lists of the group 5 is its target. -/
theorem ok5 : piece5.Ok 8 := by
  unfold Piece.Ok
  decide +kernel

/-- The group 6 with its lists. -/
def piece6 : Piece where
  fam := 1
  goal := Target.goal6
  lists := .cons Run1_0.g6 <| .cons Run1_1.g6 <| .cons Run1_2.g6 <| .cons Run1_3.g6 <| .cons Run1_4.g6 <| .cons Run1_5.g6 <| .cons Run1_6.g6 <| .nil

/-- The sum of the lists of the group 6 is its target. -/
theorem ok6 : piece6.Ok 8 := by
  unfold Piece.Ok
  decide +kernel

/-- The group 7 with its lists. -/
def piece7 : Piece where
  fam := 1
  goal := Target.goal7
  lists := .cons Run1_0.g7 <| .cons Run1_1.g7 <| .cons Run1_2.g7 <| .cons Run1_3.g7 <| .cons Run1_4.g7 <| .cons Run1_5.g7 <| .cons Run1_6.g7 <| .nil

/-- The sum of the lists of the group 7 is its target. -/
theorem ok7 : piece7.Ok 8 := by
  unfold Piece.Ok
  decide +kernel

/-- The group 8 with its lists. -/
def piece8 : Piece where
  fam := 1
  goal := Target.goal8
  lists := .cons Run1_0.g8 <| .cons Run1_1.g8 <| .cons Run1_2.g8 <| .cons Run1_3.g8 <| .cons Run1_4.g8 <| .cons Run1_5.g8 <| .cons Run1_6.g8 <| .nil

/-- The sum of the lists of the group 8 is its target. -/
theorem ok8 : piece8.Ok 8 := by
  unfold Piece.Ok
  decide +kernel

/-- The group 9 with its lists. -/
def piece9 : Piece where
  fam := 1
  goal := Target.goal9
  lists := .cons Run1_0.g9 <| .cons Run1_1.g9 <| .cons Run1_2.g9 <| .cons Run1_3.g9 <| .cons Run1_4.g9 <| .cons Run1_5.g9 <| .cons Run1_6.g9 <| .nil

/-- The sum of the lists of the group 9 is its target. -/
theorem ok9 : piece9.Ok 8 := by
  unfold Piece.Ok
  decide +kernel

/-- The group 10 with its lists. -/
def piece10 : Piece where
  fam := 1
  goal := Target.goal10
  lists := .cons Run1_0.g10 <| .cons Run1_1.g10 <| .cons Run1_2.g10 <| .cons Run1_3.g10 <| .cons Run1_4.g10 <| .cons Run1_5.g10 <| .cons Run1_6.g10 <| .nil

/-- The sum of the lists of the group 10 is its target. -/
theorem ok10 : piece10.Ok 8 := by
  unfold Piece.Ok
  decide +kernel

end QED.FourLoop.LoopD.Traces.Groups

end

end
