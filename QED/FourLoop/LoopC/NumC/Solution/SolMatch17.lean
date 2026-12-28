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
# The stored relations and the certificates, part 17

The stored forms are those of the certificates of the file
`QED.FourLoop.LoopC.NumC.System4.Vanish0` in the new order of the columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match17_0`
number_text match17_0_bits "
480048000000000000000000000000000000000000000000000000400008000000000000000000000000000000000020
0000000000001000000008c4000010000000000000000000000000000200000000000480020024c00008000001000000
000000000000000800001000000000000000000000000080000000000000000000001e020002e0000000000000000000
081c09f8bdfe1e000000000000002000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match17_0 : List (ℕ × Form) :=
  [(13, System4.tab.r190.full System4.K N System4.tab), (73, System4.tab.r11.full System4.K N
  System4.tab), (74, System4.tab.r29.full System4.K N System4.tab), (75, System4.tab.r69.full
  System4.K N System4.tab), (76, System4.tab.r191.full System4.K N System4.tab), (81,
  System4.tab.r100.full System4.K N System4.tab), (82, System4.tab.r36.full System4.K N
  System4.tab), (83, System4.tab.r152.full System4.K N System4.tab), (84, System4.tab.r4459.full
  System4.K N System4.tab), (85, System4.tab.r99.full System4.K N System4.tab), (86,
  System4.tab.r180.full System4.K N System4.tab), (87, System4.tab.r57.full System4.K N
  System4.tab), (88, System4.tab.r4481.full System4.K N System4.tab), (90, System4.tab.r151.full
  System4.K N System4.tab), (91, System4.tab.r4452.full System4.K N System4.tab), (92,
  System4.tab.r98.full System4.K N System4.tab), (93, System4.tab.r40.full System4.K N
  System4.tab), (95, System4.tab.r59.full System4.K N System4.tab), (99, System4.tab.r37.full
  System4.K N System4.tab), (100, System4.tab.r192.full System4.K N System4.tab), (101,
  System4.tab.r41.full System4.K N System4.tab), (102, System4.tab.r56.full System4.K N
  System4.tab), (103, System4.tab.r106.full System4.K N System4.tab), (104, System4.tab.r43.full
  System4.K N System4.tab), (107, System4.tab.r4534.full System4.K N System4.tab), (114,
  System4.tab.r75.full System4.K N System4.tab), (115, System4.tab.r12.full System4.K N
  System4.tab), (116, System4.tab.r83.full System4.K N System4.tab), (123, System4.tab.r179.full
  System4.K N System4.tab), (205, System4.tab.r4495.full System4.K N System4.tab), (206,
  System4.tab.r4494.full System4.K N System4.tab), (207, System4.tab.r4496.full System4.K N
  System4.tab), (209, System4.tab.r4505.full System4.K N System4.tab), (225,
  System4.tab.r4487.full System4.K N System4.tab), (233, System4.tab.r4491.full System4.K N
  System4.tab), (234, System4.tab.r4490.full System4.K N System4.tab), (235,
  System4.tab.r4489.full System4.K N System4.tab), (236, System4.tab.r3059.full System4.K N
  System4.tab), (327, System4.big.x726.full System4.K N System4.big), (428, System4.tab.x708.full
  System4.K N System4.tab), (451, System4.tab.x703.full System4.K N System4.tab), (536,
  System4.tab.r4521.full System4.K N System4.tab), (563, System4.tab.r4473.full System4.K N
  System4.tab), (582, System4.tab.r3009.full System4.K N System4.tab), (583, System4.tab.x711.full
  System4.K N System4.tab), (586, System4.tab.r3011.full System4.K N System4.tab), (589,
  System4.tab.x720.full System4.K N System4.tab), (601, System4.tab.r1057.full System4.K N
  System4.tab), (615, System4.tab.x716.full System4.K N System4.tab), (618, System4.tab.r4497.full
  System4.K N System4.tab), (665, System4.tab.x702.full System4.K N System4.tab), (780,
  System4.tab.x717.full System4.K N System4.tab), (802, System4.tab.r4486.full System4.K N
  System4.tab), (806, System4.tab.r4467.full System4.K N System4.tab), (807,
  System4.tab.r3063.full System4.K N System4.tab), (811, System4.big.x725.full System4.K N
  System4.big), (844, System4.add.r1484.full System4.K N System4.add), (901, System4.tab.x715.full
  System4.K N System4.tab), (1043, System4.tab.r4531.full System4.K N System4.tab), (1062,
  System4.tab.x712.full System4.K N System4.tab), (1259, System4.big.x709.full System4.K N
  System4.big), (1262, System4.top.r3001.full System4.K N System4.top), (1275,
  System4.tab.r4511.full System4.K N System4.tab), (1278, System4.tab.r4180.full System4.K N
  System4.tab)]

theorem match17_0_ok : (Nat.beq (bitsOf match17_0) match17_0_bits &&
    matchPortion System4.K N K M (digit16 map4) (renum K solPerm)
      (sol.f) match17_0) = true := by
  decide +kernel

theorem match17_0_vanish : RowsVanish bad System4.value match17_0 :=
  ⟨System4.r190_vanishes, System4.r11_vanishes, System4.r29_vanishes, System4.r69_vanishes,
  System4.r191_vanishes, System4.r100_vanishes, System4.r36_vanishes, System4.r152_vanishes,
  System4.r4459_vanishes, System4.r99_vanishes, System4.r180_vanishes, System4.r57_vanishes,
  System4.r4481_vanishes, System4.r151_vanishes, System4.r4452_vanishes, System4.r98_vanishes,
  System4.r40_vanishes, System4.r59_vanishes, System4.r37_vanishes, System4.r192_vanishes,
  System4.r41_vanishes, System4.r56_vanishes, System4.r106_vanishes, System4.r43_vanishes,
  System4.r4534_vanishes, System4.r75_vanishes, System4.r12_vanishes, System4.r83_vanishes,
  System4.r179_vanishes, System4.r4495_vanishes, System4.r4494_vanishes, System4.r4496_vanishes,
  System4.r4505_vanishes, System4.r4487_vanishes, System4.r4491_vanishes, System4.r4490_vanishes,
  System4.r4489_vanishes, System4.r3059_vanishes, System4.x726_vanishes, System4.x708_vanishes,
  System4.x703_vanishes, System4.r4521_vanishes, System4.r4473_vanishes, System4.r3009_vanishes,
  System4.x711_vanishes, System4.r3011_vanishes, System4.x720_vanishes, System4.r1057_vanishes,
  System4.x716_vanishes, System4.r4497_vanishes, System4.x702_vanishes, System4.x717_vanishes,
  System4.r4486_vanishes, System4.r4467_vanishes, System4.r3063_vanishes, System4.x725_vanishes,
  System4.r1484_vanishes, System4.x715_vanishes, System4.r4531_vanishes, System4.x712_vanishes,
  System4.x709_vanishes, System4.r3001_vanishes, System4.r4511_vanishes, System4.r4180_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match17_1`
number_text match17_1_bits "
800000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000080000000000000000000000000000000000100000000000000820000200
000000000000000019000000000000000000000000000000000000000000000000000002000000000000000000000000
800000000000000100010000400000000082400000800000020040000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
0000000000000000000000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match17_1 : List (ℕ × Form) :=
  [(1282, System4.add.r4468.full System4.K N System4.add), (1293, System4.tab.r4510.full System4.K
  N System4.tab), (1323, System4.tab.r3043.full System4.K N System4.tab), (1346,
  System4.tab.r4518.full System4.K N System4.tab), (1349, System4.tab.x705.full System4.K N
  System4.tab), (1355, System4.tab.x710.full System4.K N System4.tab), (1394,
  System4.tab.x713.full System4.K N System4.tab), (1412, System4.add.r4501.full System4.K N
  System4.add), (1428, System4.tab.x714.full System4.K N System4.tab), (1491,
  System4.tab.x724.full System4.K N System4.tab), (1589, System4.tab.x723.full System4.K N
  System4.tab), (1804, System4.add.r4465.full System4.K N System4.add), (1807,
  System4.tab.x706.full System4.K N System4.tab), (1808, System4.tab.r4500.full System4.K N
  System4.tab), (1885, System4.tab.x704.full System4.K N System4.tab), (1905,
  System4.tab.r3101.full System4.K N System4.tab), (1911, System4.tab.x722.full System4.K N
  System4.tab), (1968, System4.add.x707.full System4.K N System4.add), (2111,
  System4.add.r4462.full System4.K N System4.add), (2669, System4.big.x721.full System4.K N
  System4.big), (3027, System4.top.x719.full System4.K N System4.top)]

theorem match17_1_ok : (Nat.beq (bitsOf match17_1) match17_1_bits &&
    matchPortion System4.K N K M (digit16 map4) (renum K solPerm)
      (sol.f) match17_1) = true := by
  decide +kernel

theorem match17_1_vanish : RowsVanish bad System4.value match17_1 :=
  ⟨System4.r4468_vanishes, System4.r4510_vanishes, System4.r3043_vanishes, System4.r4518_vanishes,
  System4.x705_vanishes, System4.x710_vanishes, System4.x713_vanishes, System4.r4501_vanishes,
  System4.x714_vanishes, System4.x724_vanishes, System4.x723_vanishes, System4.r4465_vanishes,
  System4.x706_vanishes, System4.r4500_vanishes, System4.x704_vanishes, System4.r3101_vanishes,
  System4.x722_vanishes, System4.x707_vanishes, System4.r4462_vanishes, System4.x721_vanishes,
  System4.x719_vanishes, trivial⟩

theorem match17 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor match17_0_bits match17_1_bits) :=
  ((Bits.of_portion portion4 _ match17_0_ok (match17_0_vanish))).or
    ((Bits.of_portion portion4 _ match17_1_ok (match17_1_vanish)))

end QED.FourLoop.LoopC.NumC.Solution
