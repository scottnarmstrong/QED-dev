/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.LineValue
public import QED.FourLoop.LoopD.Traces.Target
public import QED.FourLoop.LoopD.Traces.Run2_0
public import QED.FourLoop.LoopD.Traces.Run2_1
public import QED.FourLoop.LoopD.Traces.Run2_2
public import QED.FourLoop.LoopD.Traces.Run2_3
public import QED.FourLoop.LoopD.Traces.Run2_4
public import QED.FourLoop.LoopD.Traces.Run2_5
public import QED.FourLoop.LoopD.Traces.Run2_6
public import QED.FourLoop.LoopD.Traces.Run2_7
public import QED.FourLoop.LoopD.Traces.Run2_8
public import QED.FourLoop.LoopD.Traces.Run2_9

/-!
# The sums of the lists of group IV(d): the family 2

For each group of labels the sum of the lists of all runs is the target.

This file was written by a program.
-/

set_option linter.style.longLine false

@[expose] public section

noncomputable section

open QED.FourLoop.TraceKernel QED.FourLoop.TraceModel

namespace QED.FourLoop.LoopD.Traces.Groups

/-- The group 11 with its lists. -/
def piece11 : Piece where
  fam := 2
  goal := Target.goal11
  lists := .cons Run2_0.g11 <| .cons Run2_1.g11 <| .cons Run2_2.g11 <| .cons Run2_3.g11 <| .cons Run2_4.g11 <| .cons Run2_5.g11 <| .cons Run2_6.g11 <| .cons Run2_7.g11 <| .cons Run2_8.g11 <| .cons Run2_9.g11 <| .nil

/-- The sum of the lists of the group 11 is its target. -/
theorem ok11 : piece11.Ok 8 := by
  unfold Piece.Ok
  decide +kernel

/-- The group 12 with its lists. -/
def piece12 : Piece where
  fam := 2
  goal := Target.goal12
  lists := .cons Run2_0.g12 <| .cons Run2_1.g12 <| .cons Run2_2.g12 <| .cons Run2_3.g12 <| .cons Run2_4.g12 <| .cons Run2_5.g12 <| .cons Run2_6.g12 <| .cons Run2_7.g12 <| .cons Run2_8.g12 <| .cons Run2_9.g12 <| .nil

/-- The sum of the lists of the group 12 is its target. -/
theorem ok12 : piece12.Ok 8 := by
  unfold Piece.Ok
  decide +kernel

/-- The group 13 with its lists. -/
def piece13 : Piece where
  fam := 2
  goal := Target.goal13
  lists := .cons Run2_0.g13 <| .cons Run2_1.g13 <| .cons Run2_2.g13 <| .cons Run2_3.g13 <| .cons Run2_4.g13 <| .cons Run2_5.g13 <| .cons Run2_6.g13 <| .cons Run2_7.g13 <| .cons Run2_8.g13 <| .cons Run2_9.g13 <| .nil

/-- The sum of the lists of the group 13 is its target. -/
theorem ok13 : piece13.Ok 8 := by
  unfold Piece.Ok
  decide +kernel

/-- The group 14 with its lists. -/
def piece14 : Piece where
  fam := 2
  goal := Target.goal14
  lists := .cons Run2_0.g14 <| .cons Run2_1.g14 <| .cons Run2_2.g14 <| .cons Run2_3.g14 <| .cons Run2_4.g14 <| .cons Run2_5.g14 <| .cons Run2_6.g14 <| .cons Run2_7.g14 <| .cons Run2_8.g14 <| .cons Run2_9.g14 <| .nil

/-- The sum of the lists of the group 14 is its target. -/
theorem ok14 : piece14.Ok 8 := by
  unfold Piece.Ok
  decide +kernel

/-- The group 15 with its lists. -/
def piece15 : Piece where
  fam := 2
  goal := Target.goal15
  lists := .cons Run2_0.g15 <| .cons Run2_1.g15 <| .cons Run2_2.g15 <| .cons Run2_3.g15 <| .cons Run2_4.g15 <| .cons Run2_5.g15 <| .cons Run2_6.g15 <| .cons Run2_7.g15 <| .cons Run2_8.g15 <| .cons Run2_9.g15 <| .nil

/-- The sum of the lists of the group 15 is its target. -/
theorem ok15 : piece15.Ok 8 := by
  unfold Piece.Ok
  decide +kernel

/-- The group 16 with its lists. -/
def piece16 : Piece where
  fam := 2
  goal := Target.goal16
  lists := .cons Run2_0.g16 <| .cons Run2_1.g16 <| .cons Run2_2.g16 <| .cons Run2_3.g16 <| .cons Run2_4.g16 <| .cons Run2_5.g16 <| .cons Run2_6.g16 <| .cons Run2_7.g16 <| .cons Run2_8.g16 <| .cons Run2_9.g16 <| .nil

/-- The sum of the lists of the group 16 is its target. -/
theorem ok16 : piece16.Ok 8 := by
  unfold Piece.Ok
  decide +kernel

/-- The group 17 with its lists. -/
def piece17 : Piece where
  fam := 2
  goal := Target.goal17
  lists := .cons Run2_0.g17 <| .cons Run2_1.g17 <| .cons Run2_2.g17 <| .cons Run2_3.g17 <| .cons Run2_4.g17 <| .cons Run2_5.g17 <| .cons Run2_6.g17 <| .cons Run2_7.g17 <| .cons Run2_8.g17 <| .cons Run2_9.g17 <| .nil

/-- The sum of the lists of the group 17 is its target. -/
theorem ok17 : piece17.Ok 8 := by
  unfold Piece.Ok
  decide +kernel

end QED.FourLoop.LoopD.Traces.Groups

end

end
