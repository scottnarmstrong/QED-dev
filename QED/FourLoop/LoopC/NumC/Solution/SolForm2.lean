/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System3.Vanish0
public import QED.FourLoop.LoopC.NumC.Solution.SolTab
public import QED.FourLoop.LoopB.RenumberText
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion3
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored forms of the rows and the certificates, part 2

The stored forms are those of the certificates of the file
`QED.FourLoop.LoopC.NumC.System3.Vanish0` in the new order of the columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `form2_0`
number_text form2_0_bits "
400000000000000000004000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def form2_0 : List (ℕ × Form) :=
  [(122, System3.tab.d122.full System3.K N System3.tab), (202, System3.tab.d202.full System3.K N
  System3.tab)]

theorem form2_0_ok : (Nat.beq (bitsOf form2_0) form2_0_bits &&
    matchPortion System3.K N K M (digit16 map3) (renum K solPerm)
      (fun i => (rowTab i).F) form2_0) = true := by
  decide +kernel

theorem form2_0_vanish (hh3 : headsBad QED.FourLoop.LoopC.NumC.System3.heads ⊆ bad) :
    RowsVanish bad System3.value form2_0 :=
  ⟨System3.d122_vanishes, System3.d202_vanishes hh3, trivial⟩

theorem form2 (hh3 : headsBad QED.FourLoop.LoopC.NumC.System3.heads ⊆ bad) :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (form2_0_bits) :=
  (Bits.of_portion portion3 _ form2_0_ok (form2_0_vanish hh3))

end QED.FourLoop.LoopC.NumC.Solution
