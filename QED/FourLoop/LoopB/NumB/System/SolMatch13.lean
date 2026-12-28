/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.Vanish13
public import QED.FourLoop.LoopB.NumB.System.SolData
public import QED.FourLoop.LoopB.RenumberText
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored relations and the certificates, part 13

The stored forms are those of the certificates of the file `Vanish13` in the new order of the
columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match13_0`
number_text match13_0_bits "
3a00f62917060000068000080020000000006010527dec3e42bfbe801800000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match13_0 : List (ℕ × Form) :=
  [(131, tab.r477.full K N tab), (132, tab.r1745.full K N tab), (143, tab.r3372.full K N tab),
  (145, tab.r1652.full K N tab), (146, tab.r445.full K N tab), (147, tab.r640.full K N tab), (148,
  tab.r1257.full K N tab), (149, tab.r2898.full K N tab), (151, tab.r1761.full K N tab), (152,
  tab.r736.full K N tab), (153, tab.r641.full K N tab), (154, tab.r541.full K N tab), (155,
  tab.r3501.full K N tab), (156, tab.r1486.full K N tab), (157, tab.r737.full K N tab), (159,
  tab.r451.full K N tab), (161, tab.r1656.full K N tab), (166, tab.r449.full K N tab), (169,
  tab.r293.full K N tab), (170, tab.r243.full K N tab), (171, tab.r245.full K N tab), (172,
  tab.r294.full K N tab), (173, tab.r1910.full K N tab), (178, tab.r1386.full K N tab), (179,
  tab.r1382.full K N tab), (181, tab.r360.full K N tab), (182, tab.r740.full K N tab), (183,
  tab.r734.full K N tab), (184, tab.r1349.full K N tab), (186, tab.r357.full K N tab), (187,
  tab.r1338.full K N tab), (188, tab.r3128.full K N tab), (189, tab.r3014.full K N tab), (190,
  tab.r2892.full K N tab), (193, tab.r569.full K N tab), (196, tab.x283.full K N tab), (198,
  tab.r3015.full K N tab), (204, tab.x292.full K N tab), (213, tab.r359.full K N tab), (214,
  tab.r355.full K N tab), (253, tab.r2867.full K N tab), (267, tab.r184.full K N tab), (287,
  tab.r332.full K N tab), (289, tab.r232.full K N tab), (290, tab.r471.full K N tab), (313,
  tab.r1041.full K N tab), (314, tab.r2703.full K N tab), (320, tab.x273.full K N tab), (321,
  tab.r969.full K N tab), (322, tab.r739.full K N tab), (324, tab.r3512.full K N tab), (328,
  tab.r447.full K N tab), (331, tab.r450.full K N tab), (333, tab.x285.full K N tab), (337,
  tab.r592.full K N tab), (338, tab.x256.full K N tab), (340, tab.r2994.full K N tab), (341,
  tab.r1345.full K N tab), (342, tab.r1344.full K N tab), (343, tab.r3329.full K N tab), (353,
  tab.r1368.full K N tab), (355, add.x286.full K N add), (356, tab.r351.full K N tab), (357,
  tab.r348.full K N tab)]

theorem match13_0_ok : (Nat.beq (bitsOf match13_0) match13_0_bits &&
    matchAll (renum K solPerm) (sol.f) match13_0) = true := by
  decide +kernel

theorem match13_0_vanish : RowsVanish bad value match13_0 :=
  ⟨r477_vanishes, r1745_vanishes, r3372_vanishes, r1652_vanishes, r445_vanishes, r640_vanishes,
  r1257_vanishes, r2898_vanishes, r1761_vanishes, r736_vanishes, r641_vanishes, r541_vanishes,
  r3501_vanishes, r1486_vanishes, r737_vanishes, r451_vanishes, r1656_vanishes, r449_vanishes,
  r293_vanishes, r243_vanishes, r245_vanishes, r294_vanishes, r1910_vanishes, r1386_vanishes,
  r1382_vanishes, r360_vanishes, r740_vanishes, r734_vanishes, r1349_vanishes, r357_vanishes,
  r1338_vanishes, r3128_vanishes, r3014_vanishes, r2892_vanishes, r569_vanishes, x283_vanishes,
  r3015_vanishes, x292_vanishes, r359_vanishes, r355_vanishes, r2867_vanishes, r184_vanishes,
  r332_vanishes, r232_vanishes, r471_vanishes, r1041_vanishes, r2703_vanishes, x273_vanishes,
  r969_vanishes, r739_vanishes, r3512_vanishes, r447_vanishes, r450_vanishes, x285_vanishes,
  r592_vanishes, x256_vanishes, r2994_vanishes, r1345_vanishes, r1344_vanishes, r3329_vanishes,
  r1368_vanishes, x286_vanishes, r351_vanishes, r348_vanishes, trivial⟩

-- the numbers of the certificates in the list `match13_1`
number_text match13_1_bits "
2f001000168040080202fe7f780eb80002002040100020200002040000040002001800ae0bec00000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match13_1 : List (ℕ × Form) :=
  [(358, tab.r1139.full K N tab), (359, tab.r1343.full K N tab), (361, tab.x275.full K N tab),
  (362, add.r1119.full K N add), (363, tab.r1242.full K N tab), (364, tab.x279.full K N tab),
  (365, tab.r329.full K N tab), (367, tab.r3012.full K N tab), (373, tab.r2759.full K N tab),
  (374, tab.x266.full K N tab), (375, tab.r974.full K N tab), (377, tab.r653.full K N tab), (379,
  tab.r652.full K N tab), (391, tab.r1741.full K N tab), (392, tab.x270.full K N tab), (405,
  tab.r968.full K N tab), (422, tab.x267.full K N tab), (446, tab.x254.full K N tab), (453,
  tab.r607.full K N tab), (473, tab.r455.full K N tab), (481, tab.r2548.full K N tab), (496,
  tab.x257.full K N tab), (506, tab.r1720.full K N tab), (513, tab.r1721.full K N tab), (525,
  tab.r1058.full K N tab), (543, tab.r1031.full K N tab), (544, tab.r2702.full K N tab), (545,
  tab.r2701.full K N tab), (547, tab.r2735.full K N tab), (549, tab.r1038.full K N tab), (550,
  tab.r954.full K N tab), (551, tab.r732.full K N tab), (559, tab.x277.full K N tab), (560,
  tab.x259.full K N tab), (561, tab.x258.full K N tab), (562, tab.r979.full K N tab), (564,
  tab.x276.full K N tab), (565, tab.r349.full K N tab), (566, tab.x280.full K N tab), (567,
  tab.r354.full K N tab), (568, tab.r1384.full K N tab), (569, tab.r663.full K N tab), (570,
  tab.r664.full K N tab), (573, tab.r3509.full K N tab), (574, tab.x284.full K N tab), (575,
  tab.r2874.full K N tab), (576, tab.x282.full K N tab), (577, tab.r1241.full K N tab), (578,
  tab.x281.full K N tab), (579, tab.r3013.full K N tab), (581, add.x271.full K N add), (589,
  tab.r1379.full K N tab), (599, tab.x260.full K N tab), (610, tab.r962.full K N tab), (619,
  tab.r1772.full K N tab), (621, tab.r665.full K N tab), (622, add.r1213.full K N add), (624,
  tab.r1696.full K N tab), (640, tab.r599.full K N tab), (652, tab.x268.full K N tab), (653,
  tab.x264.full K N tab), (654, tab.r358.full K N tab), (655, tab.r1388.full K N tab), (657,
  tab.r1055.full K N tab)]

theorem match13_1_ok : (Nat.beq (bitsOf match13_1) match13_1_bits &&
    matchAll (renum K solPerm) (sol.f) match13_1) = true := by
  decide +kernel

theorem match13_1_vanish : RowsVanish bad value match13_1 :=
  ⟨r1139_vanishes, r1343_vanishes, x275_vanishes, r1119_vanishes, r1242_vanishes, x279_vanishes,
  r329_vanishes, r3012_vanishes, r2759_vanishes, x266_vanishes, r974_vanishes, r653_vanishes,
  r652_vanishes, r1741_vanishes, x270_vanishes, r968_vanishes, x267_vanishes, x254_vanishes,
  r607_vanishes, r455_vanishes, r2548_vanishes, x257_vanishes, r1720_vanishes, r1721_vanishes,
  r1058_vanishes, r1031_vanishes, r2702_vanishes, r2701_vanishes, r2735_vanishes, r1038_vanishes,
  r954_vanishes, r732_vanishes, x277_vanishes, x259_vanishes, x258_vanishes, r979_vanishes,
  x276_vanishes, r349_vanishes, x280_vanishes, r354_vanishes, r1384_vanishes, r663_vanishes,
  r664_vanishes, r3509_vanishes, x284_vanishes, r2874_vanishes, x282_vanishes, r1241_vanishes,
  x281_vanishes, r3013_vanishes, x271_vanishes, r1379_vanishes, x260_vanishes, r962_vanishes,
  r1772_vanishes, r665_vanishes, r1213_vanishes, r1696_vanishes, r599_vanishes, x268_vanishes,
  x264_vanishes, r358_vanishes, r1388_vanishes, r1055_vanishes, trivial⟩

-- the numbers of the certificates in the list `match13_2`
number_text match13_2_bits "
7fffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000200000020000000000000000000004000000000080000000000000010000000000000000000000
400000040000000000000000000000000000000000000000000000000000000002000000000c00000000000004000000
00000000000000000000000000000000008000c000000000000000c00000100000100002000000018f00028000000000
001fd8000e85000000000000000600002000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match13_2 : List (ℕ × Form) :=
  [(661, add.x293.full K N add), (681, tab.x274.full K N tab), (682, tab.x261.full K N tab), (744,
  tab.r2700.full K N tab), (746, tab.r2732.full K N tab), (751, tab.r1027.full K N tab), (753,
  tab.r1040.full K N tab), (754, tab.r2699.full K N tab), (755, add.x291.full K N add), (771,
  tab.x265.full K N tab), (772, tab.r1380.full K N tab), (774, tab.r1237.full K N tab), (775,
  tab.r1233.full K N tab), (776, tab.r1239.full K N tab), (777, tab.r2875.full K N tab), (778,
  tab.r2872.full K N tab), (779, tab.r3011.full K N tab), (780, tab.r3009.full K N tab), (831,
  tab.r627.full K N tab), (833, tab.r191.full K N tab), (848, add.r1320.full K N add), (849,
  tab.r3010.full K N tab), (850, tab.r3008.full K N tab), (851, tab.x263.full K N tab), (855,
  tab.x278.full K N tab), (856, tab.r1236.full K N tab), (889, tab.r478.full K N tab), (908,
  tab.r965.full K N tab), (932, add.r982.full K N add), (958, tab.r1235.full K N tab), (959,
  tab.r3007.full K N tab), (1022, tab.r649.full K N tab), (1023, tab.x290.full K N tab), (1039,
  tab.x288.full K N tab), (1202, tab.r2135.full K N tab), (1258, add.x287.full K N add), (1259,
  tab.r457.full K N tab), (1297, add.r1064.full K N add), (1530, add.r1418.full K N add), (1558,
  tab.x289.full K N tab), (1648, tab.r2749.full K N tab), (1711, add.x262.full K N add), (1754,
  big.r2717.full K N big), (1841, tab.r528.full K N tab), (1869, add.x269.full K N add), (2245,
  tab.x272.full K N tab), (3077, tab.r201.full K N tab), (3078, tab.r182.full K N tab), (3079,
  tab.r785.full K N tab), (3080, tab.r200.full K N tab), (3081, tab.x255.full K N tab), (3082,
  tab.r786.full K N tab), (3083, tab.r545.full K N tab), (3084, tab.r1336.full K N tab), (3085,
  tab.r1341.full K N tab), (3086, tab.r1333.full K N tab), (3087, tab.r1334.full K N tab), (3088,
  tab.r1337.full K N tab), (3089, tab.r1820.full K N tab), (3090, tab.r179.full K N tab), (3091,
  tab.r1339.full K N tab), (3092, tab.r1347.full K N tab), (3093, tab.r1342.full K N tab), (3094,
  tab.r1332.full K N tab)]

theorem match13_2_ok : (Nat.beq (bitsOf match13_2) match13_2_bits &&
    matchAll (renum K solPerm) (sol.f) match13_2) = true := by
  decide +kernel

theorem match13_2_vanish : RowsVanish bad value match13_2 :=
  ⟨x293_vanishes, x274_vanishes, x261_vanishes, r2700_vanishes, r2732_vanishes, r1027_vanishes,
  r1040_vanishes, r2699_vanishes, x291_vanishes, x265_vanishes, r1380_vanishes, r1237_vanishes,
  r1233_vanishes, r1239_vanishes, r2875_vanishes, r2872_vanishes, r3011_vanishes, r3009_vanishes,
  r627_vanishes, r191_vanishes, r1320_vanishes, r3010_vanishes, r3008_vanishes, x263_vanishes,
  x278_vanishes, r1236_vanishes, r478_vanishes, r965_vanishes, r982_vanishes, r1235_vanishes,
  r3007_vanishes, r649_vanishes, x290_vanishes, x288_vanishes, r2135_vanishes, x287_vanishes,
  r457_vanishes, r1064_vanishes, r1418_vanishes, x289_vanishes, r2749_vanishes, x262_vanishes,
  r2717_vanishes, r528_vanishes, x269_vanishes, x272_vanishes, r201_vanishes, r182_vanishes,
  r785_vanishes, r200_vanishes, x255_vanishes, r786_vanishes, r545_vanishes, r1336_vanishes,
  r1341_vanishes, r1333_vanishes, r1334_vanishes, r1337_vanishes, r1820_vanishes, r179_vanishes,
  r1339_vanishes, r1347_vanishes, r1342_vanishes, r1332_vanishes, trivial⟩

-- the numbers of the certificates in the list `match13_3`
number_text match13_3_bits "
1f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
00000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match13_3 : List (ℕ × Form) :=
  [(3095, tab.r1340.full K N tab), (3096, tab.r479.full K N tab), (3097, tab.r480.full K N tab),
  (3098, tab.r563.full K N tab), (3099, tab.r486.full K N tab), (3100, add.r180.full K N add)]

theorem match13_3_ok : (Nat.beq (bitsOf match13_3) match13_3_bits &&
    matchAll (renum K solPerm) (sol.f) match13_3) = true := by
  decide +kernel

theorem match13_3_vanish : RowsVanish bad value match13_3 :=
  ⟨r1340_vanishes, r479_vanishes, r480_vanishes, r563_vanishes, r486_vanishes, r180_vanishes,
  trivial⟩

theorem match13 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor (Nat.lor match13_0_bits match13_1_bits) (Nat.lor match13_2_bits match13_3_bits)) :=
  (((Bits.of_list _ match13_0_ok (match13_0_vanish))).or
    ((Bits.of_list _ match13_1_ok (match13_1_vanish)))).or
    (((Bits.of_list _ match13_2_ok (match13_2_vanish))).or
    ((Bits.of_list _ match13_3_ok (match13_3_vanish))))

end QED.FourLoop.LoopB.NumB.System
