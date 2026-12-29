/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.Target.Host0
public import QED.FourLoop.GroupV.OtherFive.Target.Host1
public import QED.FourLoop.GroupV.OtherFive.Target.Host2
public import QED.FourLoop.GroupV.OtherFive.Target.Host3
public import QED.FourLoop.GroupV.OtherFive.Target.Host4
public import QED.FourLoop.GroupV.OtherFive.Target.Host5
public import QED.FourLoop.GroupV.OtherFive.Target.Host6
public import QED.FourLoop.GroupV.OtherFive.Target.Host7
public import QED.FourLoop.GroupV.OtherFive.Target.Host8
public import QED.FourLoop.GroupV.OtherFive.Target.Host9
public import QED.FourLoop.GroupV.OtherFive.Target.Host10
public import QED.FourLoop.GroupV.OtherFive.Target.Host11
public import QED.FourLoop.GroupV.OtherFive.Target.Host12
public import QED.FourLoop.GroupV.OtherFive.Target.Host13
public import QED.FourLoop.GroupV.OtherFive.Target.Host14
public import QED.FourLoop.GroupV.OtherFive.Target.Host15
public import QED.FourLoop.GroupV.OtherFive.Target.Host16
public import QED.FourLoop.GroupV.TargetCoefficients

/-!
# The target of the sets 1, 2, 4, 5 and 6

One target for the five sets together, with 2034934 labels on the 17 hosts; 118095 of them belong
to zero sectors and have a mark. `otherFiveTarget.coefficientsOf` is the coefficient of a label as a
list, for the traces and for the tables of relations.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

/-- The stored numbers for each host. -/
noncomputable def targetChunks : Fin 17 → List ℕ :=
  ![targetChunks0, targetChunks1, targetChunks2, targetChunks3, targetChunks4, targetChunks5,
    targetChunks6, targetChunks7, targetChunks8, targetChunks9, targetChunks10, targetChunks11,
    targetChunks12, targetChunks13, targetChunks14, targetChunks15, targetChunks16]

/-- **The target of the sets 1, 2, 4, 5 and 6.** -/
noncomputable def otherFiveTarget : TargetRows.Data where
  B := targetChunks
  ok k := by
    fin_cases k
    exacts [targetBlock0, targetBlock1, targetBlock2, targetBlock3, targetBlock4, targetBlock5,
      targetBlock6, targetBlock7, targetBlock8, targetBlock9, targetBlock10, targetBlock11,
      targetBlock12, targetBlock13, targetBlock14, targetBlock15, targetBlock16]

end QED.FourLoop.GroupV.OtherFive
