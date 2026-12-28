/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System8.Vanish0
public import QED.FourLoop.LoopC.NumC.Solution.SolData
public import QED.FourLoop.LoopB.RenumberText
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion8
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored relations and the certificates, part 24

The stored forms are those of the certificates of the file
`QED.FourLoop.LoopC.NumC.System8.Vanish0` in the new order of the columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match24_0`
number_text match24_0_bits "
7f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000
000000000000000000000400000000000000000008000000000000080000000000000000000000000000000000000000
0000000100001000001000000000000000000000000020000000000000000002000000001084103e800a000000000000
00000000004258c0903410800000000000000000006080000000000000a09d000100000036a000000000000000000000
000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match24_0 : List (ℕ × Form) :=
  [(133, System8.tab.r4705.full System8.K N System8.tab), (135, System8.tab.r85.full System8.K N
  System8.tab), (137, System8.tab.r4685.full System8.K N System8.tab), (138,
  System8.tab.r4684.full System8.K N System8.tab), (140, System8.tab.r4682.full System8.K N
  System8.tab), (141, System8.tab.r4683.full System8.K N System8.tab), (168,
  System8.tab.r3367.full System8.K N System8.tab), (184, System8.tab.r4693.full System8.K N
  System8.tab), (186, System8.tab.r3801.full System8.K N System8.tab), (187, System8.tab.x798.full
  System8.K N System8.tab), (188, System8.tab.r1213.full System8.K N System8.tab), (191,
  System8.tab.x778.full System8.K N System8.tab), (197, System8.tab.r1785.full System8.K N
  System8.tab), (199, System8.tab.r3187.full System8.K N System8.tab), (255,
  System8.tab.r3780.full System8.K N System8.tab), (261, System8.tab.x794.full System8.K N
  System8.tab), (262, System8.tab.r1782.full System8.K N System8.tab), (343,
  System8.tab.r3335.full System8.K N System8.tab), (348, System8.tab.r1679.full System8.K N
  System8.tab), (354, System8.tab.x789.full System8.K N System8.tab), (356, System8.tab.x793.full
  System8.K N System8.tab), (357, System8.add.r4708.full System8.K N System8.add), (364,
  System8.tab.x784.full System8.K N System8.tab), (367, System8.tab.x787.full System8.K N
  System8.tab), (374, System8.tab.r3336.full System8.K N System8.tab), (375, System8.tab.x788.full
  System8.K N System8.tab), (379, System8.tab.r4594.full System8.K N System8.tab), (380,
  System8.tab.x799.full System8.K N System8.tab), (382, System8.tab.r4715.full System8.K N
  System8.tab), (385, System8.tab.x780.full System8.K N System8.tab), (390, System8.tab.x783.full
  System8.K N System8.tab), (481, System8.tab.r1658.full System8.K N System8.tab), (483,
  System8.tab.x779.full System8.K N System8.tab), (495, System8.add.r4709.full System8.K N
  System8.add), (497, System8.tab.x781.full System8.K N System8.tab), (498, System8.tab.r4692.full
  System8.K N System8.tab), (499, System8.tab.r4710.full System8.K N System8.tab), (500,
  System8.tab.r4700.full System8.K N System8.tab), (501, System8.tab.x782.full System8.K N
  System8.tab), (508, System8.tab.x792.full System8.K N System8.tab), (514, System8.tab.x795.full
  System8.K N System8.tab), (519, System8.tab.x796.full System8.K N System8.tab), (524,
  System8.tab.x791.full System8.K N System8.tab), (561, System8.tab.r4589.full System8.K N
  System8.tab), (637, System8.tab.r1784.full System8.K N System8.tab), (740, System8.tab.x786.full
  System8.K N System8.tab), (764, System8.tab.r4699.full System8.K N System8.tab), (784,
  System8.tab.x797.full System8.K N System8.tab), (979, System8.tab.x785.full System8.K N
  System8.tab), (1035, System8.tab.r3563.full System8.K N System8.tab), (1114,
  System8.tab.r3742.full System8.K N System8.tab), (1306, System8.add.x790.full System8.K N
  System8.add), (3495, System8.tab.r155.full System8.K N System8.tab), (3496,
  System8.tab.r3260.full System8.K N System8.tab), (3497, System8.tab.r3482.full System8.K N
  System8.tab), (3498, System8.tab.r4444.full System8.K N System8.tab), (3499,
  System8.tab.r4651.full System8.K N System8.tab), (3500, System8.tab.r4691.full System8.K N
  System8.tab), (3501, System8.tab.r4707.full System8.K N System8.tab), (3502,
  System8.tab.r4714.full System8.K N System8.tab)]

theorem match24_0_ok : (Nat.beq (bitsOf match24_0) match24_0_bits &&
    matchPortion System8.K N K M (digit16 map8) (renum K solPerm)
      (sol.f) match24_0) = true := by
  decide +kernel

theorem match24_0_vanish : RowsVanish bad System8.value match24_0 :=
  ⟨System8.r4705_vanishes, System8.r85_vanishes, System8.r4685_vanishes, System8.r4684_vanishes,
  System8.r4682_vanishes, System8.r4683_vanishes, System8.r3367_vanishes, System8.r4693_vanishes,
  System8.r3801_vanishes, System8.x798_vanishes, System8.r1213_vanishes, System8.x778_vanishes,
  System8.r1785_vanishes, System8.r3187_vanishes, System8.r3780_vanishes, System8.x794_vanishes,
  System8.r1782_vanishes, System8.r3335_vanishes, System8.r1679_vanishes, System8.x789_vanishes,
  System8.x793_vanishes, System8.r4708_vanishes, System8.x784_vanishes, System8.x787_vanishes,
  System8.r3336_vanishes, System8.x788_vanishes, System8.r4594_vanishes, System8.x799_vanishes,
  System8.r4715_vanishes, System8.x780_vanishes, System8.x783_vanishes, System8.r1658_vanishes,
  System8.x779_vanishes, System8.r4709_vanishes, System8.x781_vanishes, System8.r4692_vanishes,
  System8.r4710_vanishes, System8.r4700_vanishes, System8.x782_vanishes, System8.x792_vanishes,
  System8.x795_vanishes, System8.x796_vanishes, System8.x791_vanishes, System8.r4589_vanishes,
  System8.r1784_vanishes, System8.x786_vanishes, System8.r4699_vanishes, System8.x797_vanishes,
  System8.x785_vanishes, System8.r3563_vanishes, System8.r3742_vanishes, System8.x790_vanishes,
  System8.r155_vanishes, System8.r3260_vanishes, System8.r3482_vanishes, System8.r4444_vanishes,
  System8.r4651_vanishes, System8.r4691_vanishes, System8.r4707_vanishes, System8.r4714_vanishes,
  trivial⟩

theorem match24 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (match24_0_bits) :=
  (Bits.of_portion portion8 _ match24_0_ok (match24_0_vanish))

end QED.FourLoop.LoopC.NumC.Solution
