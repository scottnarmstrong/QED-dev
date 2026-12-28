/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System3.Vanish3
public import QED.FourLoop.LoopC.NumC.Solution.SolData
public import QED.FourLoop.LoopB.RenumberText
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion3
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored relations and the certificates, part 15

The stored forms are those of the certificates of the file
`QED.FourLoop.LoopC.NumC.System3.Vanish3` in the new order of the columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match15_0`
number_text match15_0_bits "
538b0180000000020288082000000004000002c000000000008000200001100004218020008180000000100800001000
004400000000000000140000510000c0000c0000004000000000002020c000001004900000100a001000000400000000
2000020000000000000000000001000000400000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match15_0 : List (ℕ × Form) :=
  [(46, System3.tab.x674.full System3.K N System3.tab), (72, System3.tab.x573.full System3.K N
  System3.tab), (161, System3.add.x489.full System3.K N System3.add), (181, System3.add.r4271.full
  System3.K N System3.add), (218, System3.tab.x689.full System3.K N System3.tab), (244,
  System3.tab.x634.full System3.K N System3.tab), (257, System3.tab.x586.full System3.K N
  System3.tab), (259, System3.tab.x589.full System3.K N System3.tab), (268, System3.tab.x609.full
  System3.K N System3.tab), (292, System3.tab.x604.full System3.K N System3.tab), (295,
  System3.tab.x625.full System3.K N System3.tab), (298, System3.tab.x594.full System3.K N
  System3.tab), (308, System3.tab.x637.full System3.K N System3.tab), (334, System3.add.x485.full
  System3.K N System3.add), (335, System3.add.r4342.full System3.K N System3.add), (341,
  System3.add.r4327.full System3.K N System3.add), (349, System3.tab.x690.full System3.K N
  System3.tab), (398, System3.tab.x672.full System3.K N System3.tab), (426, System3.tab.x599.full
  System3.K N System3.tab), (427, System3.tab.x663.full System3.K N System3.tab), (446,
  System3.add.x455.full System3.K N System3.add), (447, System3.add.x456.full System3.K N
  System3.add), (464, System3.tab.x620.full System3.K N System3.tab), (468, System3.tab.x605.full
  System3.K N System3.tab), (470, System3.tab.x574.full System3.K N System3.tab), (490,
  System3.tab.x581.full System3.K N System3.tab), (492, System3.tab.x639.full System3.K N
  System3.tab), (554, System3.big.x195.full System3.K N System3.big), (558, System3.tab.x673.full
  System3.K N System3.tab), (580, System3.big.x660.full System3.K N System3.big), (603,
  System3.add.x524.full System3.K N System3.add), (612, System3.tab.x696.full System3.K N
  System3.tab), (647, System3.tab.x579.full System3.K N System3.tab), (648, System3.tab.x608.full
  System3.K N System3.tab), (655, System3.tab.x569.full System3.K N System3.tab), (669,
  System3.tab.x686.full System3.K N System3.tab), (679, System3.tab.x619.full System3.K N
  System3.tab), (680, System3.tab.x584.full System3.K N System3.tab), (685, System3.add.r4333.full
  System3.K N System3.add), (690, System3.add.r4280.full System3.K N System3.add), (708,
  System3.tab.x572.full System3.K N System3.tab), (712, System3.tab.x676.full System3.K N
  System3.tab), (733, System3.tab.x633.full System3.K N System3.tab), (751, System3.big.r2001.full
  System3.K N System3.big), (798, System3.tab.x698.full System3.K N System3.tab), (799,
  System3.top.x701.full System3.K N System3.top), (801, System3.top.x700.full System3.K N
  System3.top), (826, System3.big.x669.full System3.K N System3.big), (861, System3.tab.x653.full
  System3.K N System3.tab), (867, System3.tab.x585.full System3.K N System3.tab), (875,
  System3.add.x667.full System3.K N System3.add), (879, System3.tab.x592.full System3.K N
  System3.tab), (881, System3.tab.x684.full System3.K N System3.tab), (889, System3.tab.x655.full
  System3.K N System3.tab), (927, System3.tab.x612.full System3.K N System3.tab), (928,
  System3.tab.x617.full System3.K N System3.tab), (936, System3.add.r4294.full System3.K N
  System3.add), (937, System3.add.r4339.full System3.K N System3.add), (939,
  System3.add.r4315.full System3.K N System3.add), (943, System3.add.r4288.full System3.K N
  System3.add), (944, System3.add.r4286.full System3.K N System3.add), (945,
  System3.add.r4326.full System3.K N System3.add), (948, System3.add.r4287.full System3.K N
  System3.add), (950, System3.add.r4308.full System3.K N System3.add)]

theorem match15_0_ok : (Nat.beq (bitsOf match15_0) match15_0_bits &&
    matchPortion System3.K N K M (digit16 map3) (renum K solPerm)
      (sol.f) match15_0) = true := by
  decide +kernel

theorem match15_0_vanish : RowsVanish bad System3.value match15_0 :=
  ⟨System3.x674_vanishes, System3.x573_vanishes, System3.x489_vanishes, System3.r4271_vanishes,
  System3.x689_vanishes, System3.x634_vanishes, System3.x586_vanishes, System3.x589_vanishes,
  System3.x609_vanishes, System3.x604_vanishes, System3.x625_vanishes, System3.x594_vanishes,
  System3.x637_vanishes, System3.x485_vanishes, System3.r4342_vanishes, System3.r4327_vanishes,
  System3.x690_vanishes, System3.x672_vanishes, System3.x599_vanishes, System3.x663_vanishes,
  System3.x455_vanishes, System3.x456_vanishes, System3.x620_vanishes, System3.x605_vanishes,
  System3.x574_vanishes, System3.x581_vanishes, System3.x639_vanishes, System3.x195_vanishes,
  System3.x673_vanishes, System3.x660_vanishes, System3.x524_vanishes, System3.x696_vanishes,
  System3.x579_vanishes, System3.x608_vanishes, System3.x569_vanishes, System3.x686_vanishes,
  System3.x619_vanishes, System3.x584_vanishes, System3.r4333_vanishes, System3.r4280_vanishes,
  System3.x572_vanishes, System3.x676_vanishes, System3.x633_vanishes, System3.r2001_vanishes,
  System3.x698_vanishes, System3.x701_vanishes, System3.x700_vanishes, System3.x669_vanishes,
  System3.x653_vanishes, System3.x585_vanishes, System3.x667_vanishes, System3.x592_vanishes,
  System3.x684_vanishes, System3.x655_vanishes, System3.x612_vanishes, System3.x617_vanishes,
  System3.r4294_vanishes, System3.r4339_vanishes, System3.r4315_vanishes, System3.r4288_vanishes,
  System3.r4286_vanishes, System3.r4326_vanishes, System3.r4287_vanishes, System3.r4308_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match15_1`
number_text match15_1_bits "
40000000000070040100000c000000142500200000000802000828200000002000010000000000000000040140000000
000000001000800002000000000001009380000200010044000000000000004000000000001000000000000010001000
400810008000001100000800000020004200100020000000000800010000400000000000000000000000004020000000
000000008800000000203000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
00000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match15_1 : List (ℕ × Form) :=
  [(956, System3.tab.x665.full System3.K N System3.tab), (957, System3.tab.x627.full System3.K N
  System3.tab), (965, System3.tab.x602.full System3.K N System3.tab), (1003, System3.big.x305.full
  System3.K N System3.big), (1007, System3.big.x541.full System3.K N System3.big), (1069,
  System3.tab.x624.full System3.K N System3.tab), (1078, System3.tab.x640.full System3.K N
  System3.tab), (1182, System3.add.r4374.full System3.K N System3.add), (1200,
  System3.add.r4318.full System3.K N System3.add), (1219, System3.tab.x603.full System3.K N
  System3.tab), (1261, System3.big.x598.full System3.K N System3.big), (1276,
  System3.tab.x626.full System3.K N System3.tab), (1289, System3.tab.x670.full System3.K N
  System3.tab), (1294, System3.tab.x607.full System3.K N System3.tab), (1309,
  System3.top.x699.full System3.K N System3.top), (1339, System3.tab.x578.full System3.K N
  System3.tab), (1360, System3.tab.x688.full System3.K N System3.tab), (1364,
  System3.tab.x679.full System3.K N System3.tab), (1391, System3.tab.x649.full System3.K N
  System3.tab), (1404, System3.tab.x588.full System3.K N System3.tab), (1411,
  System3.tab.x630.full System3.K N System3.tab), (1422, System3.tab.x597.full System3.K N
  System3.tab), (1436, System3.tab.x662.full System3.K N System3.tab), (1452,
  System3.tab.x645.full System3.K N System3.tab), (1508, System3.add.r4395.full System3.K N
  System3.add), (1558, System3.tab.x678.full System3.K N System3.tab), (1618,
  System3.tab.x680.full System3.K N System3.tab), (1622, System3.tab.x658.full System3.K N
  System3.tab), (1632, System3.tab.x654.full System3.K N System3.tab), (1649,
  System3.tab.x685.full System3.K N System3.tab), (1671, System3.tab.x615.full System3.K N
  System3.tab), (1672, System3.tab.x614.full System3.K N System3.tab), (1673,
  System3.tab.x611.full System3.K N System3.tab), (1676, System3.tab.x656.full System3.K N
  System3.tab), (1679, System3.tab.x610.full System3.K N System3.tab), (1688,
  System3.tab.x583.full System3.K N System3.tab), (1737, System3.tab.x664.full System3.K N
  System3.tab), (1759, System3.tab.x642.full System3.K N System3.tab), (1772,
  System3.tab.x643.full System3.K N System3.tab), (1838, System3.add.r4356.full System3.K N
  System3.add), (1840, System3.tab.x647.full System3.K N System3.tab), (1850,
  System3.tab.x591.full System3.K N System3.tab), (1920, System3.tab.x646.full System3.K N
  System3.tab), (1941, System3.tab.x616.full System3.K N System3.tab), (1973,
  System3.add.r515.full System3.K N System3.add), (1979, System3.tab.x681.full System3.K N
  System3.tab), (1981, System3.tab.x606.full System3.K N System3.tab), (1987,
  System3.tab.x631.full System3.K N System3.tab), (2001, System3.tab.x697.full System3.K N
  System3.tab), (2011, System3.add.x525.full System3.K N System3.add), (2045,
  System3.tab.x621.full System3.K N System3.tab), (2056, System3.tab.x691.full System3.K N
  System3.tab), (2058, System3.tab.x618.full System3.K N System3.tab), (2061,
  System3.tab.x587.full System3.K N System3.tab), (2066, System3.tab.x582.full System3.K N
  System3.tab), (2068, System3.tab.x593.full System3.K N System3.tab), (2098,
  System3.tab.x636.full System3.K N System3.tab), (2099, System3.big.x277.full System3.K N
  System3.big), (2120, System3.tab.x692.full System3.K N System3.tab), (2130,
  System3.tab.x650.full System3.K N System3.tab), (2140, System3.add.r4357.full System3.K N
  System3.add), (2141, System3.tab.x648.full System3.K N System3.tab), (2142,
  System3.tab.x677.full System3.K N System3.tab), (2190, System3.tab.x683.full System3.K N
  System3.tab)]

theorem match15_1_ok : (Nat.beq (bitsOf match15_1) match15_1_bits &&
    matchPortion System3.K N K M (digit16 map3) (renum K solPerm)
      (sol.f) match15_1) = true := by
  decide +kernel

theorem match15_1_vanish : RowsVanish bad System3.value match15_1 :=
  ⟨System3.x665_vanishes, System3.x627_vanishes, System3.x602_vanishes, System3.x305_vanishes,
  System3.x541_vanishes, System3.x624_vanishes, System3.x640_vanishes, System3.r4374_vanishes,
  System3.r4318_vanishes, System3.x603_vanishes, System3.x598_vanishes, System3.x626_vanishes,
  System3.x670_vanishes, System3.x607_vanishes, System3.x699_vanishes, System3.x578_vanishes,
  System3.x688_vanishes, System3.x679_vanishes, System3.x649_vanishes, System3.x588_vanishes,
  System3.x630_vanishes, System3.x597_vanishes, System3.x662_vanishes, System3.x645_vanishes,
  System3.r4395_vanishes, System3.x678_vanishes, System3.x680_vanishes, System3.x658_vanishes,
  System3.x654_vanishes, System3.x685_vanishes, System3.x615_vanishes, System3.x614_vanishes,
  System3.x611_vanishes, System3.x656_vanishes, System3.x610_vanishes, System3.x583_vanishes,
  System3.x664_vanishes, System3.x642_vanishes, System3.x643_vanishes, System3.r4356_vanishes,
  System3.x647_vanishes, System3.x591_vanishes, System3.x646_vanishes, System3.x616_vanishes,
  System3.r515_vanishes, System3.x681_vanishes, System3.x606_vanishes, System3.x631_vanishes,
  System3.x697_vanishes, System3.x525_vanishes, System3.x621_vanishes, System3.x691_vanishes,
  System3.x618_vanishes, System3.x587_vanishes, System3.x582_vanishes, System3.x593_vanishes,
  System3.x636_vanishes, System3.x277_vanishes, System3.x692_vanishes, System3.x650_vanishes,
  System3.r4357_vanishes, System3.x648_vanishes, System3.x677_vanishes, System3.x683_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match15_2`
number_text match15_2_bits "
100000000040000002000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match15_2 : List (ℕ × Form) :=
  [(2201, System3.tab.x580.full System3.K N System3.tab), (2230, System3.tab.x628.full System3.K N
  System3.tab), (2268, System3.big.x657.full System3.K N System3.big)]

theorem match15_2_ok : (Nat.beq (bitsOf match15_2) match15_2_bits &&
    matchPortion System3.K N K M (digit16 map3) (renum K solPerm)
      (sol.f) match15_2) = true := by
  decide +kernel

theorem match15_2_vanish : RowsVanish bad System3.value match15_2 :=
  ⟨System3.x580_vanishes, System3.x628_vanishes, System3.x657_vanishes, trivial⟩

theorem match15 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor match15_0_bits (Nat.lor match15_1_bits match15_2_bits)) :=
  ((Bits.of_portion portion3 _ match15_0_ok (match15_0_vanish))).or
    (((Bits.of_portion portion3 _ match15_1_ok (match15_1_vanish))).or
    ((Bits.of_portion portion3 _ match15_2_ok (match15_2_vanish))))

end QED.FourLoop.LoopC.NumC.Solution
