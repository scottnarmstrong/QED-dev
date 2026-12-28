/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System2.Vanish1
public import QED.FourLoop.LoopC.NumC.Solution.SolData
public import QED.FourLoop.LoopB.RenumberText
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion2
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored relations and the certificates, part 11

The stored forms are those of the certificates of the file
`QED.FourLoop.LoopC.NumC.System2.Vanish1` in the new order of the columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match11_0`
number_text match11_0_bits "
200000000100000000004080104040000000000000002000000000000001008000000000000000000000000000000000
000000000000000000000200004000000020000002000000002000000000000000000000400000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
0000000000000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match11_0 : List (ℕ × Form) :=
  [(2702, System2.tab.x366.full System2.K N System2.tab), (2789, System2.tab.x391.full System2.K N
  System2.tab), (2825, System2.big.x337.full System2.K N System2.big), (2853,
  System2.tab.x348.full System2.K N System2.tab), (2886, System2.tab.x368.full System2.K N
  System2.tab), (2905, System2.tab.x365.full System2.K N System2.tab), (3127,
  System2.tab.x433.full System2.K N System2.tab), (3136, System2.tab.x405.full System2.K N
  System2.tab), (3197, System2.tab.x326.full System2.K N System2.tab), (3262,
  System2.tab.x402.full System2.K N System2.tab), (3270, System2.tab.x427.full System2.K N
  System2.tab), (3276, System2.tab.x419.full System2.K N System2.tab), (3287,
  System2.tab.x432.full System2.K N System2.tab), (3294, System2.tab.x442.full System2.K N
  System2.tab), (3336, System2.tab.x447.full System2.K N System2.tab), (3373,
  System2.tab.x407.full System2.K N System2.tab)]

theorem match11_0_ok : (Nat.beq (bitsOf match11_0) match11_0_bits &&
    matchPortion System2.K N K M (digit16 map2) (renum K solPerm)
      (sol.f) match11_0) = true := by
  decide +kernel

theorem match11_0_vanish : RowsVanish bad System2.value match11_0 :=
  ⟨System2.x366_vanishes, System2.x391_vanishes, System2.x337_vanishes, System2.x348_vanishes,
  System2.x368_vanishes, System2.x365_vanishes, System2.x433_vanishes, System2.x405_vanishes,
  System2.x326_vanishes, System2.x402_vanishes, System2.x427_vanishes, System2.x419_vanishes,
  System2.x432_vanishes, System2.x442_vanishes, System2.x447_vanishes, System2.x407_vanishes,
  trivial⟩

theorem match11 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (match11_0_bits) :=
  (Bits.of_portion portion2 _ match11_0_ok (match11_0_vanish))

end QED.FourLoop.LoopC.NumC.Solution
