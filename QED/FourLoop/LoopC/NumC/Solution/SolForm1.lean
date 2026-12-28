/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System2.Vanish0
public import QED.FourLoop.LoopC.NumC.Solution.SolTab
public import QED.FourLoop.LoopB.RenumberText
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion2
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored forms of the rows and the certificates, part 1

The stored forms are those of the certificates of the file
`QED.FourLoop.LoopC.NumC.System2.Vanish0` in the new order of the columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `form1_0`
number_text form1_0_bits "
30000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def form1_0 : List (ℕ × Form) :=
  [(208, System2.tab.d208.full System2.K N System2.tab), (209, System2.tab.d209.full System2.K N
  System2.tab)]

theorem form1_0_ok : (Nat.beq (bitsOf form1_0) form1_0_bits &&
    matchPortion System2.K N K M (digit16 map2) (renum K solPerm)
      (fun i => (rowTab i).F) form1_0) = true := by
  decide +kernel

theorem form1_0_vanish : RowsVanish bad System2.value form1_0 :=
  ⟨System2.d208_vanishes, System2.d209_vanishes, trivial⟩

theorem form1 :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (form1_0_bits) :=
  (Bits.of_portion portion2 _ form1_0_ok (form1_0_vanish))

end QED.FourLoop.LoopC.NumC.Solution
