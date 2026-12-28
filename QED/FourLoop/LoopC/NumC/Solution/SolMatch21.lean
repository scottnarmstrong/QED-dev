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
# The stored relations and the certificates, part 21

The stored forms are those of the certificates of the file
`QED.FourLoop.LoopC.NumC.System5.Vanish0` in the new order of the columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match21_0`
number_text match21_0_bits "
100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match21_0 : List (ℕ × Form) :=
  [(1912, System5.huge.x731.full System5.K N System5.huge)]

theorem match21_0_ok : (Nat.beq (bitsOf match21_0) match21_0_bits &&
    matchPortion System5.K N K M (digit16 map5) (renum K solPerm)
      (sol.f) match21_0) = true := by
  decide +kernel

theorem match21_0_vanish : RowsVanish bad System5.value match21_0 :=
  ⟨System5.x731_vanishes, trivial⟩

theorem match21 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (match21_0_bits) :=
  (Bits.of_portion portion5 _ match21_0_ok (match21_0_vanish))

end QED.FourLoop.LoopC.NumC.Solution
