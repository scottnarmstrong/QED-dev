/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Long.System2.Vanish0
public import QED.FourLoop.LoopC.NumC.Solution.SolTab
public import QED.FourLoop.LoopB.RenumberText
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion10
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored forms of the rows and the certificates, part 4

The stored forms are those of the certificates of the file
`QED.FourLoop.LoopC.NumC.Long.System2.Vanish0` in the new order of the columns, so they tend to
zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `form4_0`
number_text form4_0_bits "
8000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def form4_0 : List (ℕ × Form) :=
  [(219, Long.System2.tab.d219.full Long.System2.K 223 Long.System2.tab)]

theorem form4_0_ok : (Nat.beq (bitsOf form4_0) form4_0_bits &&
    matchPortion Long.System2.K 223 K M (digit16 map10) (renum K solPerm)
      (fun i => (rowTab i).F) form4_0) = true := by
  decide +kernel

theorem form4_0_vanish : RowsVanish bad Long.System2.value form4_0 :=
  ⟨Long.System2.d219_vanishes, trivial⟩

theorem form4 :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (form4_0_bits) :=
  (Bits.of_portion portion10 _ form4_0_ok (form4_0_vanish))

end QED.FourLoop.LoopC.NumC.Solution
