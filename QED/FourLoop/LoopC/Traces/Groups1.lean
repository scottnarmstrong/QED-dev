/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.TableCheck
public import QED.FourLoop.LoopC.Traces.Target
public import QED.FourLoop.LoopC.Traces.Place0
public import QED.FourLoop.LoopC.Traces.Place1
public import QED.FourLoop.LoopC.Traces.Place3
public import QED.FourLoop.LoopC.Traces.Place5
public import QED.FourLoop.LoopC.Traces.Place6
public import QED.FourLoop.LoopC.Traces.Place7

/-!
# The sums of the lists of group IV(c): the groups 0 to 5

For each group of labels the sum of the lists of all traces, with their factors, is the target.

This file was written by a program.
-/

@[expose] public section

noncomputable section

open QED.FourLoop.TraceKernel QED.FourLoop.TraceModel

namespace QED.FourLoop.LoopC.Traces.Groups

/-- The sum of the lists of the group 0 is its target. -/
theorem sum0 : checkParts (ord 72041036939001855 8 10) (placeParts 0
    ![(.cons Place0.g0 .nil), .nil, .nil, (.cons Place3.g0 .nil), .nil, .nil, .nil, .nil])
    8 Target.goal0 = true := by
  decide +kernel

/-- The sum of the lists of the group 1 is its target. -/
theorem sum1 : checkParts (ord 72041036939001855 8 10) (placeParts 0
    ![(.cons Place0.g1 .nil), .nil, .nil, (.cons Place3.g1 .nil), .nil, .nil, .nil, .nil])
    8 Target.goal1 = true := by
  decide +kernel

/-- The sum of the lists of the group 2 is its target. -/
theorem sum2 : checkParts (ord 72041036939001855 8 10) (placeParts 0
    ![(.cons Place0.g2 .nil), .nil, .nil, (.cons Place3.g2 .nil), .nil, .nil, .nil, .nil])
    8 Target.goal2 = true := by
  decide +kernel

/-- The sum of the lists of the group 3 is its target. -/
theorem sum3 : checkParts (ord 72041036939001855 8 10) (placeParts 0
    ![(.cons Place0.g3 .nil), .nil, .nil, (.cons Place3.g3 .nil), .nil, .nil, .nil, .nil])
    8 Target.goal3 = true := by
  decide +kernel

/-- The sum of the lists of the group 4 is its target. -/
theorem sum4 : checkParts (ord 72041036939001855 8 10) (placeParts 0
    ![(.cons Place0.g4 .nil), .nil, .nil, (.cons Place3.g4 .nil), .nil, .nil, .nil, .nil])
    8 Target.goal4 = true := by
  decide +kernel

/-- The sum of the lists of the group 5 is its target. -/
theorem sum5 : checkParts (ord 72041036939001855 8 10) (placeParts 0
    ![.nil, (.cons Place1.g5 .nil), .nil, .nil, .nil,
      (.cons Place5.g5 .nil), (.cons Place6.g5 .nil), (.cons Place7.g5 .nil)])
    8 Target.goal5 = true := by
  decide +kernel

end QED.FourLoop.LoopC.Traces.Groups

end

end
