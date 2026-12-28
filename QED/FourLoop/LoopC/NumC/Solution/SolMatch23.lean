/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System7.Vanish0
public import QED.FourLoop.LoopC.NumC.Solution.SolData
public import QED.FourLoop.LoopB.RenumberText
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion7
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored relations and the certificates, part 23

The stored forms are those of the certificates of the file
`QED.FourLoop.LoopC.NumC.System7.Vanish0` in the new order of the columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match23_0`
number_text match23_0_bits "
100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
0000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match23_0 : List (ℕ × Form) :=
  [(1284, System7.add.x777.full System7.K N System7.add)]

theorem match23_0_ok : (Nat.beq (bitsOf match23_0) match23_0_bits &&
    matchPortion System7.K N K M (digit16 map7) (renum K solPerm)
      (sol.f) match23_0) = true := by
  decide +kernel

theorem match23_0_vanish : RowsVanish bad System7.value match23_0 :=
  ⟨System7.x777_vanishes, trivial⟩

theorem match23 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (match23_0_bits) :=
  (Bits.of_portion portion7 _ match23_0_ok (match23_0_vanish))

end QED.FourLoop.LoopC.NumC.Solution
