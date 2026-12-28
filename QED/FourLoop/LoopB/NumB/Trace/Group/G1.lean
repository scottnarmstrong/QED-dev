/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.TableCheck
public import QED.FourLoop.LoopB.NumB.Trace.Goal
public import QED.FourLoop.LoopB.NumB.Trace.Lists.V1_1
public import QED.FourLoop.LoopB.NumB.Trace.Lists.V1_2
public import QED.FourLoop.LoopB.NumB.Trace.Lists.V1_3
public import QED.FourLoop.LoopB.NumB.Trace.Lists.V1_4
public import QED.FourLoop.LoopB.NumB.Trace.Lists.V1_5
public import QED.FourLoop.LoopB.NumB.Trace.Lists.V1_6
public import QED.FourLoop.LoopB.NumB.Trace.Lists.V1_7
public import QED.FourLoop.LoopB.NumB.Trace.Lists.V1_8
public import QED.FourLoop.LoopB.NumB.Trace.Lists.V1_9
public import QED.FourLoop.LoopB.NumB.Trace.Lists.V1_10
public import QED.FourLoop.LoopB.NumB.Trace.Lists.V1_11
public import QED.FourLoop.LoopB.NumB.Trace.Lists.V1_12
public import QED.FourLoop.LoopB.NumB.Trace.Lists.S1_1
public import QED.FourLoop.LoopB.NumB.Trace.Lists.S1_2

/-!
# The sums of the lists of group IV(b): the groups 0 to 8

For each group of labels the sum of the lists of all passes, with their factors, is the target. This
file was written by a program.
-/

@[expose] public section

noncomputable section

open QED.FourLoop.TraceKernel QED.FourLoop.TraceModel QED.FourLoop.LoopB.Table

namespace QED.FourLoop.LoopB.NumB.Trace

/-- The lists of the group 0 for the arrangement 1. -/
def two0_1 : Tabs :=
    .cons V1_1.g0 <| .cons V1_2.g0 <| .cons V1_3.g0 <| .cons V1_4.g0 <| .cons V1_5.g0 <|
    .cons V1_6.g0 <| .cons V1_7.g0 <| .cons V1_8.g0 <| .cons V1_9.g0 <| .cons V1_10.g0 <|
    .cons V1_11.g0 <| .cons V1_12.g0 <| .cons S1_1.g0 <| .cons S1_2.g0 <| .nil

/-- The sum of the lists of the group 0 is its target. -/
theorem sum0 : checkParts (ord 72057589759737855 6 7)
    (bareParts 4 2 ![.nil, two0_1, .nil] .nil) 1 goal0 = true := by
  decide +kernel

/-- The lists of the group 1 for the arrangement 1. -/
def two1_1 : Tabs :=
    .cons V1_1.g1 <| .cons V1_2.g1 <| .cons V1_3.g1 <| .cons V1_4.g1 <| .cons V1_5.g1 <|
    .cons V1_6.g1 <| .cons V1_7.g1 <| .cons V1_8.g1 <| .cons V1_9.g1 <| .cons V1_10.g1 <|
    .cons V1_11.g1 <| .cons V1_12.g1 <| .cons S1_1.g1 <| .cons S1_2.g1 <| .nil

/-- The sum of the lists of the group 1 is its target. -/
theorem sum1 : checkParts (ord 72057589759737855 6 7)
    (bareParts 4 2 ![.nil, two1_1, .nil] .nil) 1 goal1 = true := by
  decide +kernel

/-- The lists of the group 2 for the arrangement 1. -/
def two2_1 : Tabs :=
    .cons V1_1.g2 <| .cons V1_2.g2 <| .cons V1_3.g2 <| .cons V1_4.g2 <| .cons V1_5.g2 <|
    .cons V1_6.g2 <| .cons V1_7.g2 <| .cons V1_8.g2 <| .cons V1_9.g2 <| .cons V1_10.g2 <|
    .cons V1_11.g2 <| .cons V1_12.g2 <| .cons S1_1.g2 <| .cons S1_2.g2 <| .nil

/-- The sum of the lists of the group 2 is its target. -/
theorem sum2 : checkParts (ord 72057589759737855 6 7)
    (bareParts 4 2 ![.nil, two2_1, .nil] .nil) 1 goal2 = true := by
  decide +kernel

/-- The lists of the group 3 for the arrangement 1. -/
def two3_1 : Tabs :=
    .cons V1_1.g3 <| .cons V1_2.g3 <| .cons V1_3.g3 <| .cons V1_4.g3 <| .cons V1_5.g3 <|
    .cons V1_6.g3 <| .cons V1_7.g3 <| .cons V1_8.g3 <| .cons V1_9.g3 <| .cons V1_10.g3 <|
    .cons V1_11.g3 <| .cons V1_12.g3 <| .cons S1_1.g3 <| .cons S1_2.g3 <| .nil

/-- The sum of the lists of the group 3 is its target. -/
theorem sum3 : checkParts (ord 72057589759737855 6 7)
    (bareParts 4 2 ![.nil, two3_1, .nil] .nil) 1 goal3 = true := by
  decide +kernel

/-- The lists of the group 4 for the arrangement 1. -/
def two4_1 : Tabs :=
    .cons V1_1.g4 <| .cons V1_2.g4 <| .cons V1_3.g4 <| .cons V1_4.g4 <| .cons V1_5.g4 <|
    .cons V1_6.g4 <| .cons V1_7.g4 <| .cons V1_8.g4 <| .cons V1_9.g4 <| .cons V1_10.g4 <|
    .cons V1_11.g4 <| .cons V1_12.g4 <| .cons S1_1.g4 <| .cons S1_2.g4 <| .nil

/-- The sum of the lists of the group 4 is its target. -/
theorem sum4 : checkParts (ord 72057589759737855 6 7)
    (bareParts 4 2 ![.nil, two4_1, .nil] .nil) 1 goal4 = true := by
  decide +kernel

/-- The lists of the group 5 for the arrangement 1. -/
def two5_1 : Tabs :=
    .cons V1_1.g5 <| .cons V1_2.g5 <| .cons V1_3.g5 <| .cons V1_4.g5 <| .cons V1_5.g5 <|
    .cons V1_6.g5 <| .cons V1_7.g5 <| .cons V1_8.g5 <| .cons V1_9.g5 <| .cons V1_10.g5 <|
    .cons V1_11.g5 <| .cons V1_12.g5 <| .cons S1_1.g5 <| .cons S1_2.g5 <| .nil

/-- The sum of the lists of the group 5 is its target. -/
theorem sum5 : checkParts (ord 72057589759737855 6 7)
    (bareParts 4 2 ![.nil, two5_1, .nil] .nil) 1 goal5 = true := by
  decide +kernel

/-- The lists of the group 6 for the arrangement 1. -/
def two6_1 : Tabs :=
    .cons V1_1.g6 <| .cons V1_2.g6 <| .cons V1_3.g6 <| .cons V1_4.g6 <| .cons V1_5.g6 <|
    .cons V1_6.g6 <| .cons V1_7.g6 <| .cons V1_8.g6 <| .cons V1_9.g6 <| .cons V1_10.g6 <|
    .cons V1_11.g6 <| .cons V1_12.g6 <| .cons S1_1.g6 <| .cons S1_2.g6 <| .nil

/-- The sum of the lists of the group 6 is its target. -/
theorem sum6 : checkParts (ord 72057589759737855 6 7)
    (bareParts 4 2 ![.nil, two6_1, .nil] .nil) 1 goal6 = true := by
  decide +kernel

/-- The lists of the group 7 for the arrangement 1. -/
def two7_1 : Tabs :=
    .cons V1_1.g7 <| .cons V1_2.g7 <| .cons V1_3.g7 <| .cons V1_4.g7 <| .cons V1_5.g7 <|
    .cons V1_6.g7 <| .cons V1_7.g7 <| .cons V1_8.g7 <| .cons V1_9.g7 <| .cons V1_10.g7 <|
    .cons V1_11.g7 <| .cons V1_12.g7 <| .cons S1_1.g7 <| .cons S1_2.g7 <| .nil

/-- The sum of the lists of the group 7 is its target. -/
theorem sum7 : checkParts (ord 72057589759737855 6 7)
    (bareParts 4 2 ![.nil, two7_1, .nil] .nil) 1 goal7 = true := by
  decide +kernel

/-- The lists of the group 8 for the arrangement 1. -/
def two8_1 : Tabs :=
    .cons V1_1.g8 <| .cons V1_2.g8 <| .cons V1_3.g8 <| .cons V1_4.g8 <| .cons V1_5.g8 <|
    .cons V1_6.g8 <| .cons V1_7.g8 <| .cons V1_8.g8 <| .cons V1_9.g8 <| .cons V1_10.g8 <|
    .cons V1_11.g8 <| .cons V1_12.g8 <| .cons S1_1.g8 <| .cons S1_2.g8 <| .nil

/-- The sum of the lists of the group 8 is its target. -/
theorem sum8 : checkParts (ord 72057589759737855 6 7)
    (bareParts 4 2 ![.nil, two8_1, .nil] .nil) 1 goal8 = true := by
  decide +kernel

end QED.FourLoop.LoopB.NumB.Trace

end

end
