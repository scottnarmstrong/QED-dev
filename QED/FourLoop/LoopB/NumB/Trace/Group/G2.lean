/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.TableCheck
public import QED.FourLoop.LoopB.NumB.Trace.Goal
public import QED.FourLoop.LoopB.NumB.Trace.Lists.V0_1
public import QED.FourLoop.LoopB.NumB.Trace.Lists.V0_2
public import QED.FourLoop.LoopB.NumB.Trace.Lists.V0_3
public import QED.FourLoop.LoopB.NumB.Trace.Lists.V0_4
public import QED.FourLoop.LoopB.NumB.Trace.Lists.V0_5
public import QED.FourLoop.LoopB.NumB.Trace.Lists.V0_6
public import QED.FourLoop.LoopB.NumB.Trace.Lists.V0_7
public import QED.FourLoop.LoopB.NumB.Trace.Lists.V0_8
public import QED.FourLoop.LoopB.NumB.Trace.Lists.V0_9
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
public import QED.FourLoop.LoopB.NumB.Trace.Lists.V2_1
public import QED.FourLoop.LoopB.NumB.Trace.Lists.V2_2
public import QED.FourLoop.LoopB.NumB.Trace.Lists.V2_3
public import QED.FourLoop.LoopB.NumB.Trace.Lists.V2_4
public import QED.FourLoop.LoopB.NumB.Trace.Lists.V2_5
public import QED.FourLoop.LoopB.NumB.Trace.Lists.V2_6
public import QED.FourLoop.LoopB.NumB.Trace.Lists.V2_7
public import QED.FourLoop.LoopB.NumB.Trace.Lists.V2_8
public import QED.FourLoop.LoopB.NumB.Trace.Lists.V2_9
public import QED.FourLoop.LoopB.NumB.Trace.Lists.V2_10
public import QED.FourLoop.LoopB.NumB.Trace.Lists.S0_1
public import QED.FourLoop.LoopB.NumB.Trace.Lists.S1_1
public import QED.FourLoop.LoopB.NumB.Trace.Lists.S1_2
public import QED.FourLoop.LoopB.NumB.Trace.Lists.S2_1
public import QED.FourLoop.LoopB.NumB.Trace.Lists.S2_2
public import QED.FourLoop.LoopB.NumB.Trace.Lists.One

/-!
# The sums of the lists of group IV(b): the groups 9 to 17

For each group of labels the sum of the lists of all passes, with their factors, is the target. This
file was written by a program.
-/

@[expose] public section

noncomputable section

open QED.FourLoop.TraceKernel QED.FourLoop.TraceModel QED.FourLoop.LoopB.Table

namespace QED.FourLoop.LoopB.NumB.Trace

/-- The lists of the group 9 for the arrangement 1. -/
def two9_1 : Tabs :=
    .cons V1_1.g9 <| .cons V1_2.g9 <| .cons V1_3.g9 <| .cons V1_4.g9 <| .cons V1_5.g9 <|
    .cons V1_6.g9 <| .cons V1_7.g9 <| .cons V1_8.g9 <| .cons V1_9.g9 <| .cons V1_10.g9 <|
    .cons V1_11.g9 <| .cons V1_12.g9 <| .cons S1_1.g9 <| .cons S1_2.g9 <| .nil

/-- The sum of the lists of the group 9 is its target. -/
theorem sum9 : checkParts (ord 72057589759737855 6 7)
    (bareParts 4 2 ![.nil, two9_1, .nil] .nil) 1 goal9 = true := by
  decide +kernel

/-- The lists of the group 10 for the arrangement 1. -/
def two10_1 : Tabs :=
    .cons V1_1.g10 <| .cons V1_2.g10 <| .cons V1_3.g10 <| .cons V1_4.g10 <| .cons V1_5.g10 <|
    .cons V1_6.g10 <| .cons V1_7.g10 <| .cons V1_8.g10 <| .cons V1_9.g10 <| .cons V1_10.g10 <|
    .cons V1_11.g10 <| .cons V1_12.g10 <| .cons S1_1.g10 <| .cons S1_2.g10 <| .nil

/-- The sum of the lists of the group 10 is its target. -/
theorem sum10 : checkParts (ord 72057589759737855 6 7)
    (bareParts 4 2 ![.nil, two10_1, .nil] .nil) 1 goal10 = true := by
  decide +kernel

/-- The lists of the group 11 for the arrangement 1. -/
def two11_1 : Tabs :=
    .cons V1_1.g11 <| .cons V1_2.g11 <| .cons V1_3.g11 <| .cons V1_4.g11 <| .cons V1_5.g11 <|
    .cons V1_6.g11 <| .cons V1_7.g11 <| .cons V1_8.g11 <| .cons V1_9.g11 <| .cons V1_10.g11 <|
    .cons V1_11.g11 <| .cons V1_12.g11 <| .cons S1_1.g11 <| .cons S1_2.g11 <| .nil

/-- The sum of the lists of the group 11 is its target. -/
theorem sum11 : checkParts (ord 72057589759737855 6 7)
    (bareParts 4 2 ![.nil, two11_1, .nil] .nil) 1 goal11 = true := by
  decide +kernel

/-- The lists of the group 12 for the arrangement 1. -/
def two12_1 : Tabs :=
    .cons V1_1.g12 <| .cons V1_2.g12 <| .cons V1_3.g12 <| .cons V1_4.g12 <| .cons V1_5.g12 <|
    .cons V1_6.g12 <| .cons V1_7.g12 <| .cons V1_8.g12 <| .cons V1_9.g12 <| .cons V1_10.g12 <|
    .cons V1_11.g12 <| .cons V1_12.g12 <| .cons S1_1.g12 <| .cons S1_2.g12 <| .nil

/-- The sum of the lists of the group 12 is its target. -/
theorem sum12 : checkParts (ord 72057589759737855 6 7)
    (bareParts 4 2 ![.nil, two12_1, .nil] .nil) 1 goal12 = true := by
  decide +kernel

/-- The lists of the group 13 for the arrangement 1. -/
def two13_1 : Tabs :=
    .cons V1_1.g13 <| .cons V1_2.g13 <| .cons V1_3.g13 <| .cons V1_4.g13 <| .cons V1_5.g13 <|
    .cons V1_6.g13 <| .cons V1_7.g13 <| .cons V1_8.g13 <| .cons V1_9.g13 <| .cons V1_10.g13 <|
    .cons V1_11.g13 <| .cons V1_12.g13 <| .cons S1_1.g13 <| .cons S1_2.g13 <| .nil

/-- The sum of the lists of the group 13 is its target. -/
theorem sum13 : checkParts (ord 72057589759737855 6 7)
    (bareParts 4 2 ![.nil, two13_1, .nil] .nil) 1 goal13 = true := by
  decide +kernel

/-- The lists of the group 14 for the arrangement 0. -/
def two14_0 : Tabs :=
    .cons V0_1.g14 <| .cons V0_2.g14 <| .cons V0_3.g14 <| .cons V0_4.g14 <| .cons V0_5.g14 <|
    .cons V0_6.g14 <| .cons V0_7.g14 <| .cons V0_8.g14 <| .cons V0_9.g14 <| .cons S0_1.g14 <| .nil

/-- The lists of the group 14 for the arrangement 2. -/
def two14_2 : Tabs :=
    .cons V2_1.g14 <| .cons V2_2.g14 <| .cons V2_3.g14 <| .cons V2_4.g14 <| .cons V2_5.g14 <|
    .cons V2_6.g14 <| .cons V2_7.g14 <| .cons V2_8.g14 <| .cons V2_9.g14 <| .cons V2_10.g14 <|
    .cons S2_1.g14 <| .cons S2_2.g14 <| .nil

/-- The lists of the group 14 without inner photon. -/
def one14 : Tabs := .cons One.g14_0 <| .cons One.g14_2 <| .nil

/-- The sum of the lists of the group 14 is its target. -/
theorem sum14 : checkParts (ord 72056562994118655 6 9)
    (bareParts 4 2 ![two14_0, .nil, two14_2] one14) 1 goal14 = true := by
  decide +kernel

/-- The lists of the group 15 for the arrangement 0. -/
def two15_0 : Tabs :=
    .cons V0_1.g15 <| .cons V0_2.g15 <| .cons V0_3.g15 <| .cons V0_4.g15 <| .cons V0_5.g15 <|
    .cons V0_6.g15 <| .cons V0_7.g15 <| .cons V0_8.g15 <| .cons V0_9.g15 <| .cons S0_1.g15 <| .nil

/-- The lists of the group 15 for the arrangement 2. -/
def two15_2 : Tabs :=
    .cons V2_1.g15 <| .cons V2_2.g15 <| .cons V2_3.g15 <| .cons V2_4.g15 <| .cons V2_5.g15 <|
    .cons V2_6.g15 <| .cons V2_7.g15 <| .cons V2_8.g15 <| .cons V2_9.g15 <| .cons V2_10.g15 <|
    .cons S2_1.g15 <| .cons S2_2.g15 <| .nil

/-- The lists of the group 15 without inner photon. -/
def one15 : Tabs := .cons One.g15_0 <| .nil

/-- The sum of the lists of the group 15 is its target. -/
theorem sum15 : checkParts (ord 72056562994118655 6 9)
    (bareParts 4 2 ![two15_0, .nil, two15_2] one15) 1 goal15 = true := by
  decide +kernel

/-- The lists of the group 16 for the arrangement 0. -/
def two16_0 : Tabs :=
    .cons V0_1.g16 <| .cons V0_2.g16 <| .cons V0_3.g16 <| .cons V0_4.g16 <| .cons V0_5.g16 <|
    .cons V0_6.g16 <| .cons V0_7.g16 <| .cons V0_8.g16 <| .cons V0_9.g16 <| .cons S0_1.g16 <| .nil

/-- The lists of the group 16 for the arrangement 2. -/
def two16_2 : Tabs :=
    .cons V2_1.g16 <| .cons V2_2.g16 <| .cons V2_3.g16 <| .cons V2_4.g16 <| .cons V2_5.g16 <|
    .cons V2_6.g16 <| .cons V2_7.g16 <| .cons V2_8.g16 <| .cons V2_9.g16 <| .cons V2_10.g16 <|
    .cons S2_1.g16 <| .cons S2_2.g16 <| .nil

/-- The lists of the group 16 without inner photon. -/
def one16 : Tabs := .cons One.g16_0 <| .cons One.g16_2 <| .nil

/-- The sum of the lists of the group 16 is its target. -/
theorem sum16 : checkParts (ord 72056562994118655 6 9)
    (bareParts 4 2 ![two16_0, .nil, two16_2] one16) 1 goal16 = true := by
  decide +kernel

/-- The lists of the group 17 for the arrangement 0. -/
def two17_0 : Tabs :=
    .cons V0_1.g17 <| .cons V0_2.g17 <| .cons V0_3.g17 <| .cons V0_4.g17 <| .cons V0_5.g17 <|
    .cons V0_6.g17 <| .cons V0_7.g17 <| .cons V0_8.g17 <| .cons V0_9.g17 <| .cons S0_1.g17 <| .nil

/-- The lists of the group 17 for the arrangement 2. -/
def two17_2 : Tabs :=
    .cons V2_1.g17 <| .cons V2_2.g17 <| .cons V2_3.g17 <| .cons V2_4.g17 <| .cons V2_5.g17 <|
    .cons V2_6.g17 <| .cons V2_7.g17 <| .cons V2_8.g17 <| .cons V2_9.g17 <| .cons V2_10.g17 <|
    .cons S2_1.g17 <| .cons S2_2.g17 <| .nil

/-- The lists of the group 17 without inner photon. -/
def one17 : Tabs :=  .nil

/-- The sum of the lists of the group 17 is its target. -/
theorem sum17 : checkParts (ord 72056562994118655 6 9)
    (bareParts 4 2 ![two17_0, .nil, two17_2] one17) 1 goal17 = true := by
  decide +kernel

end QED.FourLoop.LoopB.NumB.Trace

end

end
