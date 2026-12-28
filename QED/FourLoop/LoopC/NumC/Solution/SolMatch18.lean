/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System4.Vanish0
public import QED.FourLoop.LoopC.NumC.Solution.SolData
public import QED.FourLoop.LoopB.RenumberText
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion4
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored relations and the certificates, part 18

The stored forms are those of the certificates of the file
`QED.FourLoop.LoopC.NumC.System4.Vanish0` in the new order of the columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match18_0`
number_text match18_0_bits "
100000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
0000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match18_0 : List (ℕ × Form) :=
  [(3320, System4.add.r2906.full System4.K N System4.add), (3468, System4.add.r4266.full System4.K
  N System4.add)]

theorem match18_0_ok : (Nat.beq (bitsOf match18_0) match18_0_bits &&
    matchPortion System4.K N K M (digit16 map4) (renum K solPerm)
      (sol.f) match18_0) = true := by
  decide +kernel

theorem match18_0_vanish : RowsVanish bad System4.value match18_0 :=
  ⟨System4.r2906_vanishes, System4.r4266_vanishes, trivial⟩

theorem match18 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (match18_0_bits) :=
  (Bits.of_portion portion4 _ match18_0_ok (match18_0_vanish))

end QED.FourLoop.LoopC.NumC.Solution
