/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System5.Vanish0
public import QED.FourLoop.LoopC.NumC.Solution.SolData
public import QED.FourLoop.LoopB.RenumberText
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion5
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored relations and the certificates, part 19

The stored forms are those of the certificates of the file
`QED.FourLoop.LoopC.NumC.System5.Vanish0` in the new order of the columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match19_0`
number_text match19_0_bits "
100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
0004000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match19_0 : List (ℕ × Form) :=
  [(230, System5.huge.x729.full System5.K N System5.huge), (1008, System5.huge.x730.full System5.K
  N System5.huge)]

theorem match19_0_ok : (Nat.beq (bitsOf match19_0) match19_0_bits &&
    matchPortion System5.K N K M (digit16 map5) (renum K solPerm)
      (sol.f) match19_0) = true := by
  decide +kernel

theorem match19_0_vanish : RowsVanish bad System5.value match19_0 :=
  ⟨System5.x729_vanishes, System5.x730_vanishes, trivial⟩

theorem match19 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (match19_0_bits) :=
  (Bits.of_portion portion5 _ match19_0_ok (match19_0_vanish))

end QED.FourLoop.LoopC.NumC.Solution
