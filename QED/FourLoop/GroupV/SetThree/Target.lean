/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Target.Host0
public import QED.FourLoop.GroupV.SetThree.Target.Host1
public import QED.FourLoop.GroupV.SetThree.Target.Host2
public import QED.FourLoop.GroupV.SetThree.Target.Host3
public import QED.FourLoop.GroupV.TargetCoefficients

/-!
# The target of set 3

The target has 170016 labels on the hosts 0 to 3. `setThreeTarget.coefficientsOf` is the
coefficient of a label as a list, for the traces and for the tables of relations;
`setThreeTarget.targetOnHost_eq` is the sum over the rows of a host.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree

/-- The stored numbers for each host. Only the first four hosts have labels. -/
noncomputable def targetChunks : Fin 17 → List ℕ :=
  ![targetChunks0, targetChunks1, targetChunks2, targetChunks3,
    [], [], [], [], [], [], [], [], [], [], [], [], []]

/-- A host without labels. -/
theorem targetBlock_nil (k : Fin 17) : TargetRows.Block k [] := ⟨rfl, rfl⟩

/-- **The target of set 3.** -/
noncomputable def setThreeTarget : TargetRows.Data where
  B := targetChunks
  ok k := by
    fin_cases k
    exacts [targetBlock0, targetBlock1, targetBlock2, targetBlock3, targetBlock_nil _,
      targetBlock_nil _, targetBlock_nil _, targetBlock_nil _, targetBlock_nil _,
      targetBlock_nil _, targetBlock_nil _, targetBlock_nil _, targetBlock_nil _,
      targetBlock_nil _, targetBlock_nil _, targetBlock_nil _, targetBlock_nil _]

end QED.FourLoop.GroupV.SetThree
