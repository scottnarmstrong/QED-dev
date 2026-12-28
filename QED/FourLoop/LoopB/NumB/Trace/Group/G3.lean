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
public import QED.FourLoop.LoopB.NumB.Trace.Lists.S2_1
public import QED.FourLoop.LoopB.NumB.Trace.Lists.S2_2
public import QED.FourLoop.LoopB.NumB.Trace.Lists.One

/-!
# The sums of the lists of group IV(b): the groups 18 to 26

For each group of labels the sum of the lists of all passes, with their factors, is the target. This
file was written by a program.
-/

@[expose] public section

noncomputable section

open QED.FourLoop.TraceKernel QED.FourLoop.TraceModel QED.FourLoop.LoopB.Table

namespace QED.FourLoop.LoopB.NumB.Trace

/-- The lists of the group 18 for the arrangement 0. -/
def two18_0 : Tabs :=
    .cons V0_1.g18 <| .cons V0_2.g18 <| .cons V0_3.g18 <| .cons V0_4.g18 <| .cons V0_5.g18 <|
    .cons V0_6.g18 <| .cons V0_7.g18 <| .cons V0_8.g18 <| .cons V0_9.g18 <| .cons S0_1.g18 <| .nil

/-- The lists of the group 18 for the arrangement 2. -/
def two18_2 : Tabs :=
    .cons V2_1.g18 <| .cons V2_2.g18 <| .cons V2_3.g18 <| .cons V2_4.g18 <| .cons V2_5.g18 <|
    .cons V2_6.g18 <| .cons V2_7.g18 <| .cons V2_8.g18 <| .cons V2_9.g18 <| .cons V2_10.g18 <|
    .cons S2_1.g18 <| .cons S2_2.g18 <| .nil

/-- The lists of the group 18 without inner photon. -/
def one18 : Tabs := .cons One.g18_0 <| .cons One.g18_2 <| .nil

/-- The sum of the lists of the group 18 is its target. -/
theorem sum18 : checkParts (ord 72056562994118655 6 9)
    (bareParts 4 2 ![two18_0, .nil, two18_2] one18) 1 goal18 = true := by
  decide +kernel

/-- The lists of the group 19 for the arrangement 0. -/
def two19_0 : Tabs :=
    .cons V0_1.g19 <| .cons V0_2.g19 <| .cons V0_3.g19 <| .cons V0_4.g19 <| .cons V0_5.g19 <|
    .cons V0_6.g19 <| .cons V0_7.g19 <| .cons V0_8.g19 <| .cons V0_9.g19 <| .cons S0_1.g19 <| .nil

/-- The lists of the group 19 for the arrangement 2. -/
def two19_2 : Tabs :=
    .cons V2_1.g19 <| .cons V2_2.g19 <| .cons V2_3.g19 <| .cons V2_4.g19 <| .cons V2_5.g19 <|
    .cons V2_6.g19 <| .cons V2_7.g19 <| .cons V2_8.g19 <| .cons V2_9.g19 <| .cons V2_10.g19 <|
    .cons S2_1.g19 <| .cons S2_2.g19 <| .nil

/-- The lists of the group 19 without inner photon. -/
def one19 : Tabs := .cons One.g19_0 <| .cons One.g19_2 <| .cons One.g19_4 <| .nil

/-- The sum of the lists of the group 19 is its target. -/
theorem sum19 : checkParts (ord 72056562994118655 6 9)
    (bareParts 4 2 ![two19_0, .nil, two19_2] one19) 1 goal19 = true := by
  decide +kernel

/-- The lists of the group 20 for the arrangement 0. -/
def two20_0 : Tabs :=
    .cons V0_1.g20 <| .cons V0_2.g20 <| .cons V0_3.g20 <| .cons V0_4.g20 <| .cons V0_5.g20 <|
    .cons V0_6.g20 <| .cons V0_7.g20 <| .cons V0_8.g20 <| .cons V0_9.g20 <| .cons S0_1.g20 <| .nil

/-- The lists of the group 20 for the arrangement 2. -/
def two20_2 : Tabs :=
    .cons V2_1.g20 <| .cons V2_2.g20 <| .cons V2_3.g20 <| .cons V2_4.g20 <| .cons V2_5.g20 <|
    .cons V2_6.g20 <| .cons V2_7.g20 <| .cons V2_8.g20 <| .cons V2_9.g20 <| .cons V2_10.g20 <|
    .cons S2_1.g20 <| .cons S2_2.g20 <| .nil

/-- The lists of the group 20 without inner photon. -/
def one20 : Tabs := .cons One.g20_0 <| .cons One.g20_2 <| .cons One.g20_4 <| .nil

/-- The sum of the lists of the group 20 is its target. -/
theorem sum20 : checkParts (ord 72056562994118655 6 9)
    (bareParts 4 2 ![two20_0, .nil, two20_2] one20) 1 goal20 = true := by
  decide +kernel

/-- The lists of the group 21 for the arrangement 0. -/
def two21_0 : Tabs :=
    .cons V0_1.g21 <| .cons V0_2.g21 <| .cons V0_3.g21 <| .cons V0_4.g21 <| .cons V0_5.g21 <|
    .cons V0_6.g21 <| .cons V0_7.g21 <| .cons V0_8.g21 <| .cons V0_9.g21 <| .cons S0_1.g21 <| .nil

/-- The lists of the group 21 for the arrangement 2. -/
def two21_2 : Tabs :=
    .cons V2_1.g21 <| .cons V2_2.g21 <| .cons V2_3.g21 <| .cons V2_4.g21 <| .cons V2_5.g21 <|
    .cons V2_6.g21 <| .cons V2_7.g21 <| .cons V2_8.g21 <| .cons V2_9.g21 <| .cons V2_10.g21 <|
    .cons S2_1.g21 <| .cons S2_2.g21 <| .nil

/-- The lists of the group 21 without inner photon. -/
def one21 : Tabs :=  .nil

/-- The sum of the lists of the group 21 is its target. -/
theorem sum21 : checkParts (ord 72056562994118655 6 9)
    (bareParts 4 2 ![two21_0, .nil, two21_2] one21) 1 goal21 = true := by
  decide +kernel

/-- The lists of the group 22 for the arrangement 0. -/
def two22_0 : Tabs :=
    .cons V0_1.g22 <| .cons V0_2.g22 <| .cons V0_3.g22 <| .cons V0_4.g22 <| .cons V0_5.g22 <|
    .cons V0_6.g22 <| .cons V0_7.g22 <| .cons V0_8.g22 <| .cons V0_9.g22 <| .cons S0_1.g22 <| .nil

/-- The lists of the group 22 for the arrangement 2. -/
def two22_2 : Tabs :=
    .cons V2_1.g22 <| .cons V2_2.g22 <| .cons V2_3.g22 <| .cons V2_4.g22 <| .cons V2_5.g22 <|
    .cons V2_6.g22 <| .cons V2_7.g22 <| .cons V2_8.g22 <| .cons V2_9.g22 <| .cons V2_10.g22 <|
    .cons S2_1.g22 <| .cons S2_2.g22 <| .nil

/-- The lists of the group 22 without inner photon. -/
def one22 : Tabs :=  .nil

/-- The sum of the lists of the group 22 is its target. -/
theorem sum22 : checkParts (ord 72056562994118655 6 9)
    (bareParts 4 2 ![two22_0, .nil, two22_2] one22) 1 goal22 = true := by
  decide +kernel

/-- The lists of the group 23 for the arrangement 0. -/
def two23_0 : Tabs :=
    .cons V0_1.g23 <| .cons V0_2.g23 <| .cons V0_3.g23 <| .cons V0_4.g23 <| .cons V0_5.g23 <|
    .cons V0_6.g23 <| .cons V0_7.g23 <| .cons V0_8.g23 <| .cons V0_9.g23 <| .cons S0_1.g23 <| .nil

/-- The lists of the group 23 for the arrangement 2. -/
def two23_2 : Tabs :=
    .cons V2_1.g23 <| .cons V2_2.g23 <| .cons V2_3.g23 <| .cons V2_4.g23 <| .cons V2_5.g23 <|
    .cons V2_6.g23 <| .cons V2_7.g23 <| .cons V2_8.g23 <| .cons V2_9.g23 <| .cons V2_10.g23 <|
    .cons S2_1.g23 <| .cons S2_2.g23 <| .nil

/-- The lists of the group 23 without inner photon. -/
def one23 : Tabs :=  .nil

/-- The sum of the lists of the group 23 is its target. -/
theorem sum23 : checkParts (ord 72056562994118655 6 9)
    (bareParts 4 2 ![two23_0, .nil, two23_2] one23) 1 goal23 = true := by
  decide +kernel

/-- The lists of the group 24 for the arrangement 0. -/
def two24_0 : Tabs :=
    .cons V0_1.g24 <| .cons V0_2.g24 <| .cons V0_3.g24 <| .cons V0_4.g24 <| .cons V0_5.g24 <|
    .cons V0_6.g24 <| .cons V0_7.g24 <| .cons V0_8.g24 <| .cons V0_9.g24 <| .cons S0_1.g24 <| .nil

/-- The lists of the group 24 for the arrangement 2. -/
def two24_2 : Tabs :=
    .cons V2_1.g24 <| .cons V2_2.g24 <| .cons V2_3.g24 <| .cons V2_4.g24 <| .cons V2_5.g24 <|
    .cons V2_6.g24 <| .cons V2_7.g24 <| .cons V2_8.g24 <| .cons V2_9.g24 <| .cons V2_10.g24 <|
    .cons S2_1.g24 <| .cons S2_2.g24 <| .nil

/-- The lists of the group 24 without inner photon. -/
def one24 : Tabs :=  .nil

/-- The sum of the lists of the group 24 is its target. -/
theorem sum24 : checkParts (ord 72056562994118655 6 9)
    (bareParts 4 2 ![two24_0, .nil, two24_2] one24) 1 goal24 = true := by
  decide +kernel

/-- The lists of the group 25 for the arrangement 0. -/
def two25_0 : Tabs :=
    .cons V0_1.g25 <| .cons V0_2.g25 <| .cons V0_3.g25 <| .cons V0_4.g25 <| .cons V0_5.g25 <|
    .cons V0_6.g25 <| .cons V0_7.g25 <| .cons V0_8.g25 <| .cons V0_9.g25 <| .cons S0_1.g25 <| .nil

/-- The lists of the group 25 for the arrangement 2. -/
def two25_2 : Tabs :=
    .cons V2_1.g25 <| .cons V2_2.g25 <| .cons V2_3.g25 <| .cons V2_4.g25 <| .cons V2_5.g25 <|
    .cons V2_6.g25 <| .cons V2_7.g25 <| .cons V2_8.g25 <| .cons V2_9.g25 <| .cons V2_10.g25 <|
    .cons S2_1.g25 <| .cons S2_2.g25 <| .nil

/-- The lists of the group 25 without inner photon. -/
def one25 : Tabs :=  .nil

/-- The sum of the lists of the group 25 is its target. -/
theorem sum25 : checkParts (ord 72056562994118655 6 9)
    (bareParts 4 2 ![two25_0, .nil, two25_2] one25) 1 goal25 = true := by
  decide +kernel

/-- The lists of the group 26 for the arrangement 0. -/
def two26_0 : Tabs :=
    .cons V0_1.g26 <| .cons V0_2.g26 <| .cons V0_3.g26 <| .cons V0_4.g26 <| .cons V0_5.g26 <|
    .cons V0_6.g26 <| .cons V0_7.g26 <| .cons V0_8.g26 <| .cons V0_9.g26 <| .cons S0_1.g26 <| .nil

/-- The lists of the group 26 for the arrangement 2. -/
def two26_2 : Tabs :=
    .cons V2_1.g26 <| .cons V2_2.g26 <| .cons V2_3.g26 <| .cons V2_4.g26 <| .cons V2_5.g26 <|
    .cons V2_6.g26 <| .cons V2_7.g26 <| .cons V2_8.g26 <| .cons V2_9.g26 <| .cons V2_10.g26 <|
    .cons S2_1.g26 <| .cons S2_2.g26 <| .nil

/-- The lists of the group 26 without inner photon. -/
def one26 : Tabs :=  .nil

/-- The sum of the lists of the group 26 is its target. -/
theorem sum26 : checkParts (ord 72056562994118655 6 9)
    (bareParts 4 2 ![two26_0, .nil, two26_2] one26) 1 goal26 = true := by
  decide +kernel

end QED.FourLoop.LoopB.NumB.Trace

end

end
