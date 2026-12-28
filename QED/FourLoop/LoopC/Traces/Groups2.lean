/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.TableCheck
public import QED.FourLoop.LoopC.Traces.Target
public import QED.FourLoop.LoopC.Traces.Place1
public import QED.FourLoop.LoopC.Traces.Place2
public import QED.FourLoop.LoopC.Traces.Place4
public import QED.FourLoop.LoopC.Traces.Place5
public import QED.FourLoop.LoopC.Traces.Place6
public import QED.FourLoop.LoopC.Traces.Place7

/-!
# The sums of the lists of group IV(c): the groups 6 to 10

For each group of labels the sum of the lists of all traces, with their factors, is the target.

This file was written by a program.
-/

@[expose] public section

noncomputable section

open QED.FourLoop.TraceKernel QED.FourLoop.TraceModel

namespace QED.FourLoop.LoopC.Traces.Groups

/-- The sum of the lists of the group 6 is its target. -/
theorem sum6 : checkParts (ord 72041036939001855 8 10) (placeParts 0
    ![.nil, (.cons Place1.g6 .nil), .nil, .nil, .nil,
      (.cons Place5.g6 .nil), (.cons Place6.g6 .nil), (.cons Place7.g6 .nil)])
    8 Target.goal6 = true := by
  decide +kernel

/-- The sum of the lists of the group 7 is its target. -/
theorem sum7 : checkParts (ord 72041036939001855 8 10) (placeParts 0
    ![.nil, (.cons Place1.g7 .nil), .nil, .nil, .nil,
      (.cons Place5.g7 .nil), (.cons Place6.g7 .nil), (.cons Place7.g7 .nil)])
    8 Target.goal7 = true := by
  decide +kernel

/-- The sum of the lists of the group 8 is its target. -/
theorem sum8 : checkParts (ord 72041036939001855 8 10) (placeParts 0
    ![.nil, .nil, (.cons Place2.g8 .nil), .nil, (.cons Place4.g8 .nil), .nil, .nil, .nil])
    8 Target.goal8 = true := by
  decide +kernel

/-- The sum of the lists of the group 9 is its target. -/
theorem sum9 : checkParts (ord 72041036939001855 8 10) (placeParts 0
    ![.nil, .nil, (.cons Place2.g9 .nil), .nil, (.cons Place4.g9 .nil), .nil, .nil, .nil])
    8 Target.goal9 = true := by
  decide +kernel

/-- The sum of the lists of the group 10 is its target. -/
theorem sum10 : checkParts (ord 72041036939001855 8 10) (placeParts 0
    ![.nil, .nil, (.cons Place2.g10 .nil), .nil, (.cons Place4.g10 .nil), .nil, .nil, .nil])
    8 Target.goal10 = true := by
  decide +kernel

end QED.FourLoop.LoopC.Traces.Groups

end

end
