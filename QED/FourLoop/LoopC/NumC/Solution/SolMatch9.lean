/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System2.Vanish0
public import QED.FourLoop.LoopC.NumC.Solution.SolData
public import QED.FourLoop.LoopB.RenumberText
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion2
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored relations and the certificates, part 9

The stored forms are those of the certificates of the file
`QED.FourLoop.LoopC.NumC.System2.Vanish0` in the new order of the columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match9_0`
number_text match9_0_bits "
100000600041b100000010000800000201800041320181020002000010000000504209000400002900400c0808000002
000000001008800011800000000001020599004000020010040200c0004000002000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match9_0 : List (ℕ × Form) :=
  [(37, System2.tab.r1943.full System2.K N System2.tab), (62, System2.tab.r3238.full System2.K N
  System2.tab), (78, System2.tab.r2986.full System2.K N System2.tab), (79, System2.tab.r1993.full
  System2.K N System2.tab), (89, System2.tab.r2470.full System2.K N System2.tab), (98,
  System2.tab.r3277.full System2.K N System2.tab), (108, System2.tab.r2642.full System2.K N
  System2.tab), (121, System2.tab.r2968.full System2.K N System2.tab), (142,
  System2.tab.r2465.full System2.K N System2.tab), (152, System2.tab.r1498.full System2.K N
  System2.tab), (155, System2.tab.r1997.full System2.K N System2.tab), (156,
  System2.tab.r2581.full System2.K N System2.tab), (159, System2.tab.r3815.full System2.K N
  System2.tab), (160, System2.tab.r3806.full System2.K N System2.tab), (162, System2.tab.r498.full
  System2.K N System2.tab), (169, System2.tab.r3324.full System2.K N System2.tab), (176,
  System2.tab.r1970.full System2.K N System2.tab), (223, System2.tab.r3407.full System2.K N
  System2.tab), (224, System2.tab.r3328.full System2.K N System2.tab), (228,
  System2.tab.r3265.full System2.K N System2.tab), (247, System2.tab.r1529.full System2.K N
  System2.tab), (251, System2.tab.r1473.full System2.K N System2.tab), (260, System2.tab.r693.full
  System2.K N System2.tab), (297, System2.tab.r2969.full System2.K N System2.tab), (323,
  System2.tab.r1971.full System2.K N System2.tab), (331, System2.tab.r1969.full System2.K N
  System2.tab), (338, System2.tab.r3704.full System2.K N System2.tab), (339,
  System2.tab.r3698.full System2.K N System2.tab), (350, System2.tab.r3607.full System2.K N
  System2.tab), (360, System2.tab.r2935.full System2.K N System2.tab), (363,
  System2.tab.r1697.full System2.K N System2.tab), (365, System2.tab.r1499.full System2.K N
  System2.tab), (386, System2.tab.r3224.full System2.K N System2.tab), (400,
  System2.tab.r3321.full System2.K N System2.tab), (403, System2.tab.r2990.full System2.K N
  System2.tab), (409, System2.tab.r3637.full System2.K N System2.tab), (414,
  System2.tab.r3796.full System2.K N System2.tab), (420, System2.tab.r3251.full System2.K N
  System2.tab), (422, System2.tab.r2577.full System2.K N System2.tab), (452,
  System2.tab.r1437.full System2.K N System2.tab), (473, System2.tab.r3054.full System2.K N
  System2.tab), (489, System2.tab.r1966.full System2.K N System2.tab), (496,
  System2.tab.r3191.full System2.K N System2.tab), (503, System2.tab.r3300.full System2.K N
  System2.tab), (504, System2.tab.r1983.full System2.K N System2.tab), (513,
  System2.tab.r3420.full System2.K N System2.tab), (516, System2.tab.r3750.full System2.K N
  System2.tab), (517, System2.tab.r1705.full System2.K N System2.tab), (520,
  System2.tab.r1172.full System2.K N System2.tab), (526, System2.tab.r1806.full System2.K N
  System2.tab), (543, System2.tab.r2640.full System2.K N System2.tab), (544,
  System2.tab.r1978.full System2.K N System2.tab), (553, System2.tab.r3824.full System2.K N
  System2.tab), (579, System2.tab.r2625.full System2.K N System2.tab), (596,
  System2.tab.r3866.full System2.K N System2.tab), (624, System2.tab.r1924.full System2.K N
  System2.tab), (628, System2.tab.r3418.full System2.K N System2.tab), (629,
  System2.tab.r1974.full System2.K N System2.tab), (631, System2.tab.r2635.full System2.K N
  System2.tab), (632, System2.tab.r2358.full System2.K N System2.tab), (638,
  System2.tab.r1767.full System2.K N System2.tab), (653, System2.tab.r3069.full System2.K N
  System2.tab), (654, System2.tab.r488.full System2.K N System2.tab), (676, System2.tab.r3837.full
  System2.K N System2.tab)]

theorem match9_0_ok : (Nat.beq (bitsOf match9_0) match9_0_bits &&
    matchPortion System2.K N K M (digit16 map2) (renum K solPerm)
      (sol.f) match9_0) = true := by
  decide +kernel

theorem match9_0_vanish : RowsVanish bad System2.value match9_0 :=
  ⟨System2.r1943_vanishes, System2.r3238_vanishes, System2.r2986_vanishes, System2.r1993_vanishes,
  System2.r2470_vanishes, System2.r3277_vanishes, System2.r2642_vanishes, System2.r2968_vanishes,
  System2.r2465_vanishes, System2.r1498_vanishes, System2.r1997_vanishes, System2.r2581_vanishes,
  System2.r3815_vanishes, System2.r3806_vanishes, System2.r498_vanishes, System2.r3324_vanishes,
  System2.r1970_vanishes, System2.r3407_vanishes, System2.r3328_vanishes, System2.r3265_vanishes,
  System2.r1529_vanishes, System2.r1473_vanishes, System2.r693_vanishes, System2.r2969_vanishes,
  System2.r1971_vanishes, System2.r1969_vanishes, System2.r3704_vanishes, System2.r3698_vanishes,
  System2.r3607_vanishes, System2.r2935_vanishes, System2.r1697_vanishes, System2.r1499_vanishes,
  System2.r3224_vanishes, System2.r3321_vanishes, System2.r2990_vanishes, System2.r3637_vanishes,
  System2.r3796_vanishes, System2.r3251_vanishes, System2.r2577_vanishes, System2.r1437_vanishes,
  System2.r3054_vanishes, System2.r1966_vanishes, System2.r3191_vanishes, System2.r3300_vanishes,
  System2.r1983_vanishes, System2.r3420_vanishes, System2.r3750_vanishes, System2.r1705_vanishes,
  System2.r1172_vanishes, System2.r1806_vanishes, System2.r2640_vanishes, System2.r1978_vanishes,
  System2.r3824_vanishes, System2.r2625_vanishes, System2.r3866_vanishes, System2.r1924_vanishes,
  System2.r3418_vanishes, System2.r1974_vanishes, System2.r2635_vanishes, System2.r2358_vanishes,
  System2.r1767_vanishes, System2.r3069_vanishes, System2.r488_vanishes, System2.r3837_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match9_1`
number_text match9_1_bits "
8000151621c00000018dc0080300000419800100000108c000000000000000010000064185046094a9ef008020000000
108402000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000
00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match9_1 : List (ℕ × Form) :=
  [(716, System2.tab.r2495.full System2.K N System2.tab), (717, System2.tab.r2998.full System2.K N
  System2.tab), (741, System2.tab.r1734.full System2.K N System2.tab), (750,
  System2.tab.r1471.full System2.K N System2.tab), (755, System2.tab.r3005.full System2.K N
  System2.tab), (760, System2.tab.r2512.full System2.K N System2.tab), (793,
  System2.tab.r3638.full System2.K N System2.tab), (803, System2.tab.r2646.full System2.K N
  System2.tab), (812, System2.tab.r3751.full System2.K N System2.tab), (813,
  System2.tab.r2965.full System2.K N System2.tab), (814, System2.tab.r3387.full System2.K N
  System2.tab), (815, System2.tab.r3165.full System2.K N System2.tab), (817,
  System2.tab.r3765.full System2.K N System2.tab), (818, System2.tab.r3416.full System2.K N
  System2.tab), (819, System2.tab.r3423.full System2.K N System2.tab), (820,
  System2.tab.r3422.full System2.K N System2.tab), (823, System2.tab.r1835.full System2.K N
  System2.tab), (825, System2.tab.r3353.full System2.K N System2.tab), (827,
  System2.tab.r1995.full System2.K N System2.tab), (830, System2.tab.r3415.full System2.K N
  System2.tab), (832, System2.tab.r3110.full System2.K N System2.tab), (835,
  System2.tab.r3634.full System2.K N System2.tab), (841, System2.tab.r3793.full System2.K N
  System2.tab), (842, System2.tab.r3201.full System2.K N System2.tab), (846,
  System2.tab.r1829.full System2.K N System2.tab), (852, System2.tab.r3252.full System2.K N
  System2.tab), (854, System2.tab.r1161.full System2.K N System2.tab), (859,
  System2.tab.r3763.full System2.K N System2.tab), (860, System2.tab.r2614.full System2.K N
  System2.tab), (866, System2.tab.r2523.full System2.K N System2.tab), (869,
  System2.tab.r1209.full System2.K N System2.tab), (870, System2.tab.r3195.full System2.K N
  System2.tab), (892, System2.tab.r3132.full System2.K N System2.tab), (962,
  System2.tab.r3332.full System2.K N System2.tab), (963, System2.tab.r1877.full System2.K N
  System2.tab), (967, System2.tab.r2191.full System2.K N System2.tab), (972,
  System2.tab.r3231.full System2.K N System2.tab), (996, System2.tab.r1776.full System2.K N
  System2.tab), (1011, System2.tab.r1719.full System2.K N System2.tab), (1012,
  System2.tab.r2956.full System2.K N System2.tab), (1015, System2.tab.r1717.full System2.K N
  System2.tab), (1016, System2.tab.r3004.full System2.K N System2.tab), (1022,
  System2.tab.r3641.full System2.K N System2.tab), (1044, System2.tab.r2997.full System2.K N
  System2.tab), (1045, System2.tab.r1223.full System2.K N System2.tab), (1055,
  System2.tab.r3411.full System2.K N System2.tab), (1066, System2.tab.r3421.full System2.K N
  System2.tab), (1067, System2.tab.r3331.full System2.K N System2.tab), (1068,
  System2.tab.r3413.full System2.K N System2.tab), (1070, System2.tab.r2951.full System2.K N
  System2.tab), (1071, System2.tab.r2955.full System2.K N System2.tab), (1075,
  System2.tab.r2947.full System2.K N System2.tab), (1076, System2.tab.r2944.full System2.K N
  System2.tab), (1106, System2.tab.r1947.full System2.K N System2.tab), (1107,
  System2.tab.r1946.full System2.K N System2.tab), (1108, System2.tab.r1945.full System2.K N
  System2.tab), (1113, System2.tab.r3868.full System2.K N System2.tab), (1117,
  System2.tab.r3202.full System2.K N System2.tab), (1118, System2.tab.r2508.full System2.K N
  System2.tab), (1120, System2.tab.r1990.full System2.K N System2.tab), (1124,
  System2.tab.r3810.full System2.K N System2.tab), (1126, System2.tab.r2556.full System2.K N
  System2.tab), (1128, System2.tab.r2550.full System2.K N System2.tab), (1147,
  System2.tab.r3527.full System2.K N System2.tab)]

theorem match9_1_ok : (Nat.beq (bitsOf match9_1) match9_1_bits &&
    matchPortion System2.K N K M (digit16 map2) (renum K solPerm)
      (sol.f) match9_1) = true := by
  decide +kernel

theorem match9_1_vanish : RowsVanish bad System2.value match9_1 :=
  ⟨System2.r2495_vanishes, System2.r2998_vanishes, System2.r1734_vanishes, System2.r1471_vanishes,
  System2.r3005_vanishes, System2.r2512_vanishes, System2.r3638_vanishes, System2.r2646_vanishes,
  System2.r3751_vanishes, System2.r2965_vanishes, System2.r3387_vanishes, System2.r3165_vanishes,
  System2.r3765_vanishes, System2.r3416_vanishes, System2.r3423_vanishes, System2.r3422_vanishes,
  System2.r1835_vanishes, System2.r3353_vanishes, System2.r1995_vanishes, System2.r3415_vanishes,
  System2.r3110_vanishes, System2.r3634_vanishes, System2.r3793_vanishes, System2.r3201_vanishes,
  System2.r1829_vanishes, System2.r3252_vanishes, System2.r1161_vanishes, System2.r3763_vanishes,
  System2.r2614_vanishes, System2.r2523_vanishes, System2.r1209_vanishes, System2.r3195_vanishes,
  System2.r3132_vanishes, System2.r3332_vanishes, System2.r1877_vanishes, System2.r2191_vanishes,
  System2.r3231_vanishes, System2.r1776_vanishes, System2.r1719_vanishes, System2.r2956_vanishes,
  System2.r1717_vanishes, System2.r3004_vanishes, System2.r3641_vanishes, System2.r2997_vanishes,
  System2.r1223_vanishes, System2.r3411_vanishes, System2.r3421_vanishes, System2.r3331_vanishes,
  System2.r3413_vanishes, System2.r2951_vanishes, System2.r2955_vanishes, System2.r2947_vanishes,
  System2.r2944_vanishes, System2.r1947_vanishes, System2.r1946_vanishes, System2.r1945_vanishes,
  System2.r3868_vanishes, System2.r3202_vanishes, System2.r2508_vanishes, System2.r1990_vanishes,
  System2.r3810_vanishes, System2.r2556_vanishes, System2.r2550_vanishes, System2.r3527_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match9_2`
number_text match9_2_bits "
9c40000010020000080000000004e00005010008000000204004800000000000402100010008a90102c0e10807dcc100
0001c0010000000001000001104008001010008000000000006100000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
0000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match9_2 : List (ℕ × Form) :=
  [(1152, System2.tab.r3172.full System2.K N System2.tab), (1157, System2.tab.r3097.full System2.K
  N System2.tab), (1158, System2.tab.r1433.full System2.K N System2.tab), (1207,
  System2.tab.r3752.full System2.K N System2.tab), (1220, System2.tab.r3417.full System2.K N
  System2.tab), (1228, System2.tab.r1759.full System2.K N System2.tab), (1243,
  System2.tab.r949.full System2.K N System2.tab), (1254, System2.tab.r1819.full System2.K N
  System2.tab), (1260, System2.tab.r1497.full System2.K N System2.tab), (1264,
  System2.tab.r2992.full System2.K N System2.tab), (1288, System2.tab.r2670.full System2.K N
  System2.tab), (1328, System2.tab.r3648.full System2.K N System2.tab), (1342,
  System2.tab.r2984.full System2.K N System2.tab), (1343, System2.tab.r1938.full System2.K N
  System2.tab), (1344, System2.tab.r1936.full System2.K N System2.tab), (1368,
  System2.tab.r1992.full System2.K N System2.tab), (1374, System2.tab.r1236.full System2.K N
  System2.tab), (1375, System2.tab.r2949.full System2.K N System2.tab), (1378,
  System2.tab.r1986.full System2.K N System2.tab), (1379, System2.tab.r1479.full System2.K N
  System2.tab), (1380, System2.tab.r1480.full System2.K N System2.tab), (1382,
  System2.tab.r2878.full System2.K N System2.tab), (1383, System2.tab.r1026.full System2.K N
  System2.tab), (1384, System2.tab.r3619.full System2.K N System2.tab), (1385,
  System2.tab.r3618.full System2.K N System2.tab), (1386, System2.tab.r3617.full System2.K N
  System2.tab), (1395, System2.tab.r2428.full System2.K N System2.tab), (1400,
  System2.tab.r1973.full System2.K N System2.tab), (1405, System2.tab.r3829.full System2.K N
  System2.tab), (1406, System2.tab.r2430.full System2.K N System2.tab), (1407,
  System2.tab.r2488.full System2.K N System2.tab), (1414, System2.tab.r3003.full System2.K N
  System2.tab), (1415, System2.tab.r3831.full System2.K N System2.tab), (1417,
  System2.tab.r2762.full System2.K N System2.tab), (1424, System2.tab.r3157.full System2.K N
  System2.tab), (1432, System2.tab.r3674.full System2.K N System2.tab), (1435,
  System2.tab.r3644.full System2.K N System2.tab), (1437, System2.tab.r2487.full System2.K N
  System2.tab), (1439, System2.tab.r1952.full System2.K N System2.tab), (1443,
  System2.tab.r3194.full System2.K N System2.tab), (1456, System2.tab.r3645.full System2.K N
  System2.tab), (1472, System2.tab.r3689.full System2.K N System2.tab), (1477,
  System2.tab.r1265.full System2.K N System2.tab), (1486, System2.tab.r1352.full System2.K N
  System2.tab), (1535, System2.tab.r3073.full System2.K N System2.tab), (1538,
  System2.tab.r3757.full System2.K N System2.tab), (1550, System2.tab.r1577.full System2.K N
  System2.tab), (1557, System2.tab.r3473.full System2.K N System2.tab), (1587,
  System2.tab.r1998.full System2.K N System2.tab), (1600, System2.tab.r1421.full System2.K N
  System2.tab), (1608, System2.tab.r651.full System2.K N System2.tab), (1610,
  System2.tab.r3653.full System2.K N System2.tab), (1629, System2.tab.r3707.full System2.K N
  System2.tab), (1630, System2.tab.r2426.full System2.K N System2.tab), (1631,
  System2.tab.r3196.full System2.K N System2.tab), (1634, System2.tab.r1439.full System2.K N
  System2.tab), (1675, System2.tab.r3676.full System2.K N System2.tab), (1697,
  System2.tab.r1956.full System2.K N System2.tab), (1708, System2.tab.r1218.full System2.K N
  System2.tab), (1734, System2.tab.r3667.full System2.K N System2.tab), (1738,
  System2.tab.r2427.full System2.K N System2.tab), (1739, System2.tab.r3657.full System2.K N
  System2.tab), (1740, System2.tab.r2909.full System2.K N System2.tab), (1743,
  System2.tab.r3693.full System2.K N System2.tab)]

theorem match9_2_ok : (Nat.beq (bitsOf match9_2) match9_2_bits &&
    matchPortion System2.K N K M (digit16 map2) (renum K solPerm)
      (sol.f) match9_2) = true := by
  decide +kernel

theorem match9_2_vanish : RowsVanish bad System2.value match9_2 :=
  ⟨System2.r3172_vanishes, System2.r3097_vanishes, System2.r1433_vanishes, System2.r3752_vanishes,
  System2.r3417_vanishes, System2.r1759_vanishes, System2.r949_vanishes, System2.r1819_vanishes,
  System2.r1497_vanishes, System2.r2992_vanishes, System2.r2670_vanishes, System2.r3648_vanishes,
  System2.r2984_vanishes, System2.r1938_vanishes, System2.r1936_vanishes, System2.r1992_vanishes,
  System2.r1236_vanishes, System2.r2949_vanishes, System2.r1986_vanishes, System2.r1479_vanishes,
  System2.r1480_vanishes, System2.r2878_vanishes, System2.r1026_vanishes, System2.r3619_vanishes,
  System2.r3618_vanishes, System2.r3617_vanishes, System2.r2428_vanishes, System2.r1973_vanishes,
  System2.r3829_vanishes, System2.r2430_vanishes, System2.r2488_vanishes, System2.r3003_vanishes,
  System2.r3831_vanishes, System2.r2762_vanishes, System2.r3157_vanishes, System2.r3674_vanishes,
  System2.r3644_vanishes, System2.r2487_vanishes, System2.r1952_vanishes, System2.r3194_vanishes,
  System2.r3645_vanishes, System2.r3689_vanishes, System2.r1265_vanishes, System2.r1352_vanishes,
  System2.r3073_vanishes, System2.r3757_vanishes, System2.r1577_vanishes, System2.r3473_vanishes,
  System2.r1998_vanishes, System2.r1421_vanishes, System2.r651_vanishes, System2.r3653_vanishes,
  System2.r3707_vanishes, System2.r2426_vanishes, System2.r3196_vanishes, System2.r1439_vanishes,
  System2.r3676_vanishes, System2.r1956_vanishes, System2.r1218_vanishes, System2.r3667_vanishes,
  System2.r2427_vanishes, System2.r3657_vanishes, System2.r2909_vanishes, System2.r3693_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match9_3`
number_text match9_3_bits "
100000000003800000000000000000000800000000000000080000000000008000000000000000000080000000400100
000011000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000001000204000000000000000000000020100000000
0000002000a0004080001108000000000080000000002000000000000000000100080700000400000000000000008003
802800002008000000000000020600000000020000020000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match9_3 : List (ℕ × Form) :=
  [(1757, System2.tab.r3164.full System2.K N System2.tab), (1781, System2.tab.r1216.full System2.K
  N System2.tab), (1821, System2.tab.r3669.full System2.K N System2.tab), (1822,
  System2.tab.r3688.full System2.K N System2.tab), (1829, System2.tab.r3649.full System2.K N
  System2.tab), (1887, System2.tab.r1987.full System2.K N System2.tab), (1897,
  System2.tab.r2739.full System2.K N System2.tab), (1919, System2.tab.r3640.full System2.K N
  System2.tab), (1921, System2.tab.r3639.full System2.K N System2.tab), (1931,
  System2.tab.r3099.full System2.K N System2.tab), (1932, System2.tab.r3643.full System2.K N
  System2.tab), (1933, System2.tab.r3642.full System2.K N System2.tab), (1947,
  System2.tab.r3671.full System2.K N System2.tab), (2014, System2.tab.r3647.full System2.K N
  System2.tab), (2036, System2.tab.r1976.full System2.K N System2.tab), (2037,
  System2.tab.r1225.full System2.K N System2.tab), (2038, System2.tab.r1985.full System2.K N
  System2.tab), (2047, System2.tab.r1210.full System2.K N System2.tab), (2060,
  System2.tab.r3673.full System2.K N System2.tab), (2137, System2.tab.r2967.full System2.K N
  System2.tab), (2179, System2.tab.r2999.full System2.K N System2.tab), (2223,
  System2.tab.r1845.full System2.K N System2.tab), (2228, System2.tab.r3690.full System2.K N
  System2.tab), (2232, System2.tab.r3682.full System2.K N System2.tab), (2251,
  System2.tab.r3125.full System2.K N System2.tab), (2258, System2.tab.r3162.full System2.K N
  System2.tab), (2273, System2.tab.r1167.full System2.K N System2.tab), (2275,
  System2.tab.r972.full System2.K N System2.tab), (2289, System2.tab.r3697.full System2.K N
  System2.tab), (2348, System2.tab.r3668.full System2.K N System2.tab), (2357,
  System2.tab.r1315.full System2.K N System2.tab), (2450, System2.tab.r2953.full System2.K N
  System2.tab), (2457, System2.tab.r3905.full System2.K N System2.tab), (2472,
  System2.tab.r3836.full System2.K N System2.tab), (3060, System2.tab.r1977.full System2.K N
  System2.tab), (3064, System2.tab.r3112.full System2.K N System2.tab), (3092,
  System2.tab.r2371.full System2.K N System2.tab), (3106, System2.tab.r3197.full System2.K N
  System2.tab), (3139, System2.tab.r3703.full System2.K N System2.tab), (3219,
  System2.tab.r3734.full System2.K N System2.tab), (3271, System2.tab.r3685.full System2.K N
  System2.tab), (3335, System2.tab.r3762.full System2.K N System2.tab), (3419,
  System2.tab.r2740.full System2.K N System2.tab), (3420, System2.tab.r2746.full System2.K N
  System2.tab), (3421, System2.tab.r2738.full System2.K N System2.tab), (3464,
  System2.tab.r1423.full System2.K N System2.tab)]

theorem match9_3_ok : (Nat.beq (bitsOf match9_3) match9_3_bits &&
    matchPortion System2.K N K M (digit16 map2) (renum K solPerm)
      (sol.f) match9_3) = true := by
  decide +kernel

theorem match9_3_vanish : RowsVanish bad System2.value match9_3 :=
  ⟨System2.r3164_vanishes, System2.r1216_vanishes, System2.r3669_vanishes, System2.r3688_vanishes,
  System2.r3649_vanishes, System2.r1987_vanishes, System2.r2739_vanishes, System2.r3640_vanishes,
  System2.r3639_vanishes, System2.r3099_vanishes, System2.r3643_vanishes, System2.r3642_vanishes,
  System2.r3671_vanishes, System2.r3647_vanishes, System2.r1976_vanishes, System2.r1225_vanishes,
  System2.r1985_vanishes, System2.r1210_vanishes, System2.r3673_vanishes, System2.r2967_vanishes,
  System2.r2999_vanishes, System2.r1845_vanishes, System2.r3690_vanishes, System2.r3682_vanishes,
  System2.r3125_vanishes, System2.r3162_vanishes, System2.r1167_vanishes, System2.r972_vanishes,
  System2.r3697_vanishes, System2.r3668_vanishes, System2.r1315_vanishes, System2.r2953_vanishes,
  System2.r3905_vanishes, System2.r3836_vanishes, System2.r1977_vanishes, System2.r3112_vanishes,
  System2.r2371_vanishes, System2.r3197_vanishes, System2.r3703_vanishes, System2.r3734_vanishes,
  System2.r3685_vanishes, System2.r3762_vanishes, System2.r2740_vanishes, System2.r2746_vanishes,
  System2.r2738_vanishes, System2.r1423_vanishes, trivial⟩

theorem match9 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor (Nat.lor match9_0_bits match9_1_bits) (Nat.lor match9_2_bits match9_3_bits)) :=
  (((Bits.of_portion portion2 _ match9_0_ok (match9_0_vanish))).or
    ((Bits.of_portion portion2 _ match9_1_ok (match9_1_vanish)))).or
    (((Bits.of_portion portion2 _ match9_2_ok (match9_2_vanish))).or
    ((Bits.of_portion portion2 _ match9_3_ok (match9_3_vanish))))

end QED.FourLoop.LoopC.NumC.Solution
