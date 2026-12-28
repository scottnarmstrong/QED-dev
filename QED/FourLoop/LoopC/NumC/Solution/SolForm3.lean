/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Long.System.Vanish0
public import QED.FourLoop.LoopC.NumC.Solution.SolTab
public import QED.FourLoop.LoopB.RenumberText
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion9
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored forms of the rows and the certificates, part 3

The stored forms are those of the certificates of the file
`QED.FourLoop.LoopC.NumC.Long.System.Vanish0` in the new order of the columns, so they tend to
zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `form3_0`
number_text form3_0_bits "
40000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def form3_0 : List (ℕ × Form) :=
  [(210, Long.System.tab.d210.full Long.System.K 216 Long.System.tab)]

theorem form3_0_ok : (Nat.beq (bitsOf form3_0) form3_0_bits &&
    matchPortion Long.System.K 216 K M (digit16 map9) (renum K solPerm)
      (fun i => (rowTab i).F) form3_0) = true := by
  decide +kernel

theorem form3_0_vanish : RowsVanish bad Long.System.value form3_0 :=
  ⟨Long.System.d210_vanishes, trivial⟩

theorem form3 :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (form3_0_bits) :=
  (Bits.of_portion portion9 _ form3_0_ok (form3_0_vanish))

end QED.FourLoop.LoopC.NumC.Solution
