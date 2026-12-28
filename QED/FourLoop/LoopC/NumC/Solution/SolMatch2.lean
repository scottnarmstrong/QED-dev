/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System.Vanish2
public import QED.FourLoop.LoopC.NumC.Solution.SolData
public import QED.FourLoop.LoopB.RenumberText
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion1
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored relations and the certificates, part 2

The stored forms are those of the certificates of the file
`QED.FourLoop.LoopC.NumC.System.Vanish2` in the new order of the columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match2_0`
number_text match2_0_bits "
84c0b000018000000000ba060080000000e0000000000000000006d01000000000000000000000000000000000000000
0000000000000000002000000000000000000000004000000000830000000100000000000000000000c0000000000000
000002200000000000600400000000000000000000000018001000000000000000000380000010400006100001000000
0000000400000000000000000000000000000000000000c00000000000000000000000000000000000002000a0000000
00000000000000100000000000000000001000000400000000000000000021480"

/-- Certificates with the numbers of their relations. -/
noncomputable def match2_0 : List (ℕ × Form) :=
  [(7, System.tab.r920.full System.K N System.tab), (10, System.tab.r1028.full System.K N
  System.tab), (12, System.tab.r925.full System.K N System.tab), (17, System.tab.r830.full
  System.K N System.tab), (94, System.tab.r926.full System.K N System.tab), (120,
  System.tab.r922.full System.K N System.tab), (200, System.tab.r927.full System.K N System.tab),
  (289, System.tab.r916.full System.K N System.tab), (291, System.tab.r909.full System.K N
  System.tab), (305, System.tab.r817.full System.K N System.tab), (458, System.tab.r921.full
  System.K N System.tab), (459, System.tab.r919.full System.K N System.tab), (614,
  System.tab.r1140.full System.K N System.tab), (668, System.tab.r771.full System.K N System.tab),
  (688, System.tab.r748.full System.K N System.tab), (693, System.tab.r910.full System.K N
  System.tab), (694, System.tab.r906.full System.K N System.tab), (714, System.tab.r828.full
  System.K N System.tab), (720, System.tab.r995.full System.K N System.tab), (747,
  System.tab.r882.full System.K N System.tab), (748, System.tab.r1046.full System.K N System.tab),
  (749, System.tab.r1044.full System.K N System.tab), (824, System.tab.r866.full System.K N
  System.tab), (839, System.tab.r1136.full System.K N System.tab), (840, System.tab.r1134.full
  System.K N System.tab), (942, System.tab.r898.full System.K N System.tab), (953,
  System.tab.r790.full System.K N System.tab), (954, System.tab.r787.full System.K N System.tab),
  (1001, System.tab.r877.full System.K N System.tab), (1005, System.tab.r868.full System.K N
  System.tab), (1082, System.tab.r1114.full System.K N System.tab), (1083, System.tab.r1113.full
  System.K N System.tab), (1164, System.tab.r1015.full System.K N System.tab), (1196,
  System.tab.r907.full System.K N System.tab), (1197, System.tab.r902.full System.K N System.tab),
  (1203, System.tab.r863.full System.K N System.tab), (1242, System.tab.r1119.full System.K N
  System.tab), (1337, System.tab.r1092.full System.K N System.tab), (1568, System.tab.r749.full
  System.K N System.tab), (1576, System.tab.r1128.full System.K N System.tab), (1578,
  System.tab.r1153.full System.K N System.tab), (1579, System.tab.r1120.full System.K N
  System.tab), (1581, System.tab.r1099.full System.K N System.tab), (1582, System.tab.r1091.full
  System.K N System.tab), (1657, System.tab.r776.full System.K N System.tab), (1658,
  System.tab.r770.full System.K N System.tab), (1659, System.tab.r884.full System.K N System.tab),
  (1691, System.tab.r827.full System.K N System.tab), (1701, System.tab.r892.full System.K N
  System.tab), (1702, System.tab.r878.full System.K N System.tab), (1709, System.tab.r947.full
  System.K N System.tab), (1711, System.tab.r1095.full System.K N System.tab), (1712,
  System.tab.r1127.full System.K N System.tab), (1713, System.tab.r1118.full System.K N
  System.tab), (1715, System.tab.r1145.full System.K N System.tab), (1755, System.tab.r918.full
  System.K N System.tab), (1756, System.tab.r917.full System.K N System.tab), (1776,
  System.tab.r895.full System.K N System.tab), (1777, System.tab.r816.full System.K N System.tab),
  (1779, System.tab.r1111.full System.K N System.tab), (1786, System.tab.r1039.full System.K N
  System.tab), (1787, System.tab.r783.full System.K N System.tab), (1790, System.tab.r829.full
  System.K N System.tab), (1795, System.tab.r1094.full System.K N System.tab)]

theorem match2_0_ok : (Nat.beq (bitsOf match2_0) match2_0_bits &&
    matchPortion System.K N K M (digit16 map1) (renum K solPerm)
      (sol.f) match2_0) = true := by
  decide +kernel

theorem match2_0_vanish : RowsVanish bad System.value match2_0 :=
  ⟨System.r920_vanishes, System.r1028_vanishes, System.r925_vanishes, System.r830_vanishes,
  System.r926_vanishes, System.r922_vanishes, System.r927_vanishes, System.r916_vanishes,
  System.r909_vanishes, System.r817_vanishes, System.r921_vanishes, System.r919_vanishes,
  System.r1140_vanishes, System.r771_vanishes, System.r748_vanishes, System.r910_vanishes,
  System.r906_vanishes, System.r828_vanishes, System.r995_vanishes, System.r882_vanishes,
  System.r1046_vanishes, System.r1044_vanishes, System.r866_vanishes, System.r1136_vanishes,
  System.r1134_vanishes, System.r898_vanishes, System.r790_vanishes, System.r787_vanishes,
  System.r877_vanishes, System.r868_vanishes, System.r1114_vanishes, System.r1113_vanishes,
  System.r1015_vanishes, System.r907_vanishes, System.r902_vanishes, System.r863_vanishes,
  System.r1119_vanishes, System.r1092_vanishes, System.r749_vanishes, System.r1128_vanishes,
  System.r1153_vanishes, System.r1120_vanishes, System.r1099_vanishes, System.r1091_vanishes,
  System.r776_vanishes, System.r770_vanishes, System.r884_vanishes, System.r827_vanishes,
  System.r892_vanishes, System.r878_vanishes, System.r947_vanishes, System.r1095_vanishes,
  System.r1127_vanishes, System.r1118_vanishes, System.r1145_vanishes, System.r918_vanishes,
  System.r917_vanishes, System.r895_vanishes, System.r816_vanishes, System.r1111_vanishes,
  System.r1039_vanishes, System.r783_vanishes, System.r829_vanishes, System.r1094_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match2_1`
number_text match2_1_bits "
80000200004000001020000000ce200009a0000200c000008000280003fa7c1806000000a10000000400000000008000
0000000000200000a8c000004000000040018000300000000080000000100000000000000a4440800040000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match2_1 : List (ℕ × Form) :=
  [(1830, System.tab.r979.full System.K N System.tab), (1847, System.tab.r880.full System.K N
  System.tab), (1854, System.tab.r831.full System.K N System.tab), (1858, System.tab.r900.full
  System.K N System.tab), (1862, System.tab.r1135.full System.K N System.tab), (1865,
  System.tab.r1101.full System.K N System.tab), (1867, System.tab.r1090.full System.K N
  System.tab), (1924, System.tab.r976.full System.K N System.tab), (1959, System.tab.r871.full
  System.K N System.tab), (1996, System.tab.r1089.full System.K N System.tab), (1997,
  System.tab.r1100.full System.K N System.tab), (2015, System.tab.r883.full System.K N
  System.tab), (2016, System.tab.r881.full System.K N System.tab), (2030, System.tab.r1112.full
  System.K N System.tab), (2062, System.tab.r886.full System.K N System.tab), (2086,
  System.tab.r815.full System.K N System.tab), (2087, System.tab.r891.full System.K N System.tab),
  (2091, System.tab.r742.full System.K N System.tab), (2093, System.tab.r1098.full System.K N
  System.tab), (2095, System.tab.r957.full System.K N System.tab), (2117, System.tab.r1133.full
  System.K N System.tab), (2175, System.tab.r893.full System.K N System.tab), (2218,
  System.tab.r835.full System.K N System.tab), (2248, System.tab.r1081.full System.K N
  System.tab), (2253, System.tab.r1035.full System.K N System.tab), (2255, System.tab.r861.full
  System.K N System.tab), (2281, System.tab.r778.full System.K N System.tab), (2282,
  System.tab.r772.full System.K N System.tab), (2291, System.tab.r773.full System.K N System.tab),
  (2292, System.tab.r769.full System.K N System.tab), (2298, System.tab.r912.full System.K N
  System.tab), (2299, System.tab.r905.full System.K N System.tab), (2300, System.tab.r904.full
  System.K N System.tab), (2301, System.tab.r897.full System.K N System.tab), (2302,
  System.tab.r901.full System.K N System.tab), (2305, System.tab.r862.full System.K N System.tab),
  (2307, System.tab.r800.full System.K N System.tab), (2308, System.tab.r1072.full System.K N
  System.tab), (2309, System.tab.r780.full System.K N System.tab), (2310, System.tab.r728.full
  System.K N System.tab), (2311, System.tab.r1102.full System.K N System.tab), (2312,
  System.tab.r955.full System.K N System.tab), (2313, System.tab.r1132.full System.K N
  System.tab), (2331, System.tab.r1109.full System.K N System.tab), (2333, System.tab.r1110.full
  System.K N System.tab), (2351, System.tab.r872.full System.K N System.tab), (2374,
  System.tab.r850.full System.K N System.tab), (2375, System.tab.r727.full System.K N System.tab),
  (2385, System.tab.r777.full System.K N System.tab), (2405, System.tab.r832.full System.K N
  System.tab), (2407, System.tab.r943.full System.K N System.tab), (2408, System.tab.r941.full
  System.K N System.tab), (2411, System.tab.r942.full System.K N System.tab), (2429,
  System.tab.r875.full System.K N System.tab), (2433, System.tab.r766.full System.K N System.tab),
  (2434, System.tab.r784.full System.K N System.tab), (2435, System.tab.r723.full System.K N
  System.tab), (2438, System.tab.r1117.full System.K N System.tab), (2439, System.tab.r944.full
  System.K N System.tab), (2469, System.tab.r889.full System.K N System.tab), (2476,
  System.tab.r847.full System.K N System.tab), (2502, System.tab.r1141.full System.K N
  System.tab), (2521, System.tab.r779.full System.K N System.tab), (2543, System.tab.r911.full
  System.K N System.tab)]

theorem match2_1_ok : (Nat.beq (bitsOf match2_1) match2_1_bits &&
    matchPortion System.K N K M (digit16 map1) (renum K solPerm)
      (sol.f) match2_1) = true := by
  decide +kernel

theorem match2_1_vanish : RowsVanish bad System.value match2_1 :=
  ⟨System.r979_vanishes, System.r880_vanishes, System.r831_vanishes, System.r900_vanishes,
  System.r1135_vanishes, System.r1101_vanishes, System.r1090_vanishes, System.r976_vanishes,
  System.r871_vanishes, System.r1089_vanishes, System.r1100_vanishes, System.r883_vanishes,
  System.r881_vanishes, System.r1112_vanishes, System.r886_vanishes, System.r815_vanishes,
  System.r891_vanishes, System.r742_vanishes, System.r1098_vanishes, System.r957_vanishes,
  System.r1133_vanishes, System.r893_vanishes, System.r835_vanishes, System.r1081_vanishes,
  System.r1035_vanishes, System.r861_vanishes, System.r778_vanishes, System.r772_vanishes,
  System.r773_vanishes, System.r769_vanishes, System.r912_vanishes, System.r905_vanishes,
  System.r904_vanishes, System.r897_vanishes, System.r901_vanishes, System.r862_vanishes,
  System.r800_vanishes, System.r1072_vanishes, System.r780_vanishes, System.r728_vanishes,
  System.r1102_vanishes, System.r955_vanishes, System.r1132_vanishes, System.r1109_vanishes,
  System.r1110_vanishes, System.r872_vanishes, System.r850_vanishes, System.r727_vanishes,
  System.r777_vanishes, System.r832_vanishes, System.r943_vanishes, System.r941_vanishes,
  System.r942_vanishes, System.r875_vanishes, System.r766_vanishes, System.r784_vanishes,
  System.r723_vanishes, System.r1117_vanishes, System.r944_vanishes, System.r889_vanishes,
  System.r847_vanishes, System.r1141_vanishes, System.r779_vanishes, System.r911_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match2_2`
number_text match2_2_bits "
1000100000000040804600000004000008009f000000000010180800000086000000004a008010a10004004302240034
028400080e580000000000207080108400000000001e4020000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
00000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match2_2 : List (ℕ × Form) :=
  [(2545, System.tab.r846.full System.K N System.tab), (2554, System.tab.r896.full System.K N
  System.tab), (2557, System.tab.r823.full System.K N System.tab), (2558, System.tab.r799.full
  System.K N System.tab), (2559, System.tab.r820.full System.K N System.tab), (2560,
  System.tab.r804.full System.K N System.tab), (2606, System.tab.r729.full System.K N System.tab),
  (2611, System.tab.r1130.full System.K N System.tab), (2616, System.tab.r1080.full System.K N
  System.tab), (2627, System.tab.r852.full System.K N System.tab), (2632, System.tab.r775.full
  System.K N System.tab), (2633, System.tab.r894.full System.K N System.tab), (2634,
  System.tab.r764.full System.K N System.tab), (2641, System.tab.r842.full System.K N System.tab),
  (2687, System.tab.r860.full System.K N System.tab), (2688, System.tab.r859.full System.K N
  System.tab), (2690, System.tab.r1051.full System.K N System.tab), (2693, System.tab.r826.full
  System.K N System.tab), (2694, System.tab.r824.full System.K N System.tab), (2695,
  System.tab.r765.full System.K N System.tab), (2703, System.tab.r818.full System.K N System.tab),
  (2718, System.tab.r1067.full System.K N System.tab), (2723, System.tab.r763.full System.K N
  System.tab), (2725, System.tab.r946.full System.K N System.tab), (2734, System.tab.r774.full
  System.K N System.tab), (2736, System.tab.r870.full System.K N System.tab), (2737,
  System.tab.r873.full System.K N System.tab), (2750, System.tab.r1069.full System.K N
  System.tab), (2753, System.tab.r759.full System.K N System.tab), (2757, System.tab.r840.full
  System.K N System.tab), (2764, System.tab.r807.full System.K N System.tab), (2765,
  System.tab.r797.full System.K N System.tab), (2770, System.tab.r849.full System.K N System.tab),
  (2782, System.tab.r757.full System.K N System.tab), (2796, System.tab.r1083.full System.K N
  System.tab), (2801, System.tab.r758.full System.K N System.tab), (2803, System.tab.r833.full
  System.K N System.tab), (2808, System.tab.r874.full System.K N System.tab), (2819,
  System.tab.r1066.full System.K N System.tab), (2829, System.tab.r724.full System.K N
  System.tab), (2831, System.tab.r1054.full System.K N System.tab), (2834, System.tab.r1053.full
  System.K N System.tab), (2869, System.tab.r834.full System.K N System.tab), (2870,
  System.tab.r848.full System.K N System.tab), (2875, System.tab.r793.full System.K N System.tab),
  (2903, System.tab.r1071.full System.K N System.tab), (2911, System.tab.r858.full System.K N
  System.tab), (2912, System.tab.r887.full System.K N System.tab), (2920, System.tab.r856.full
  System.K N System.tab), (2964, System.tab.r762.full System.K N System.tab), (2965,
  System.tab.r761.full System.K N System.tab), (2966, System.tab.r760.full System.K N System.tab),
  (2967, System.tab.r781.full System.K N System.tab), (2968, System.tab.r739.full System.K N
  System.tab), (2971, System.tab.r1065.full System.K N System.tab), (2983, System.tab.r785.full
  System.K N System.tab), (3006, System.tab.r791.full System.K N System.tab), (3037,
  System.tab.r908.full System.K N System.tab), (3038, System.tab.r899.full System.K N System.tab),
  (3042, System.tab.r903.full System.K N System.tab), (3051, System.tab.r838.full System.K N
  System.tab), (3058, System.tab.r1086.full System.K N System.tab), (3096, System.tab.r756.full
  System.K N System.tab), (3112, System.tab.r1097.full System.K N System.tab)]

theorem match2_2_ok : (Nat.beq (bitsOf match2_2) match2_2_bits &&
    matchPortion System.K N K M (digit16 map1) (renum K solPerm)
      (sol.f) match2_2) = true := by
  decide +kernel

theorem match2_2_vanish : RowsVanish bad System.value match2_2 :=
  ⟨System.r846_vanishes, System.r896_vanishes, System.r823_vanishes, System.r799_vanishes,
  System.r820_vanishes, System.r804_vanishes, System.r729_vanishes, System.r1130_vanishes,
  System.r1080_vanishes, System.r852_vanishes, System.r775_vanishes, System.r894_vanishes,
  System.r764_vanishes, System.r842_vanishes, System.r860_vanishes, System.r859_vanishes,
  System.r1051_vanishes, System.r826_vanishes, System.r824_vanishes, System.r765_vanishes,
  System.r818_vanishes, System.r1067_vanishes, System.r763_vanishes, System.r946_vanishes,
  System.r774_vanishes, System.r870_vanishes, System.r873_vanishes, System.r1069_vanishes,
  System.r759_vanishes, System.r840_vanishes, System.r807_vanishes, System.r797_vanishes,
  System.r849_vanishes, System.r757_vanishes, System.r1083_vanishes, System.r758_vanishes,
  System.r833_vanishes, System.r874_vanishes, System.r1066_vanishes, System.r724_vanishes,
  System.r1054_vanishes, System.r1053_vanishes, System.r834_vanishes, System.r848_vanishes,
  System.r793_vanishes, System.r1071_vanishes, System.r858_vanishes, System.r887_vanishes,
  System.r856_vanishes, System.r762_vanishes, System.r761_vanishes, System.r760_vanishes,
  System.r781_vanishes, System.r739_vanishes, System.r1065_vanishes, System.r785_vanishes,
  System.r791_vanishes, System.r908_vanishes, System.r899_vanishes, System.r903_vanishes,
  System.r838_vanishes, System.r1086_vanishes, System.r756_vanishes, System.r1097_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match2_3`
number_text match2_3_bits "
380020010008419b9b3c400e06ffa00000000000e9c0000e01800000ac00a00200100000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
00000000000000000000000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match2_3 : List (ℕ × Form) :=
  [(3148, System.tab.r1087.full System.K N System.tab), (3161, System.tab.r1088.full System.K N
  System.tab), (3173, System.tab.r1142.full System.K N System.tab), (3175, System.tab.r801.full
  System.K N System.tab), (3186, System.tab.r809.full System.K N System.tab), (3187,
  System.tab.r812.full System.K N System.tab), (3189, System.tab.r890.full System.K N System.tab),
  (3191, System.tab.r755.full System.K N System.tab), (3215, System.tab.r811.full System.K N
  System.tab), (3216, System.tab.r819.full System.K N System.tab), (3225, System.tab.r788.full
  System.K N System.tab), (3226, System.tab.r810.full System.K N System.tab), (3227,
  System.tab.r753.full System.K N System.tab), (3246, System.tab.r754.full System.K N System.tab),
  (3247, System.tab.r786.full System.K N System.tab), (3248, System.tab.r808.full System.K N
  System.tab), (3251, System.tab.r744.full System.K N System.tab), (3253, System.tab.r743.full
  System.K N System.tab), (3254, System.tab.r747.full System.K N System.tab), (3255,
  System.tab.r752.full System.K N System.tab), (3301, System.tab.r750.full System.K N System.tab),
  (3303, System.tab.r719.full System.K N System.tab), (3304, System.tab.r825.full System.K N
  System.tab), (3305, System.tab.r805.full System.K N System.tab), (3306, System.tab.r806.full
  System.K N System.tab), (3307, System.tab.r821.full System.K N System.tab), (3308,
  System.tab.r814.full System.K N System.tab), (3309, System.tab.r836.full System.K N System.tab),
  (3310, System.tab.r803.full System.K N System.tab), (3311, System.tab.r802.full System.K N
  System.tab), (3313, System.tab.r822.full System.K N System.tab), (3314, System.tab.r798.full
  System.K N System.tab), (3321, System.tab.r741.full System.K N System.tab), (3322,
  System.tab.r751.full System.K N System.tab), (3323, System.tab.r731.full System.K N System.tab),
  (3334, System.tab.r795.full System.K N System.tab), (3338, System.tab.r737.full System.K N
  System.tab), (3339, System.tab.r796.full System.K N System.tab), (3340, System.tab.r746.full
  System.K N System.tab), (3341, System.tab.r732.full System.K N System.tab), (3344,
  System.tab.r745.full System.K N System.tab), (3345, System.tab.r722.full System.K N System.tab),
  (3347, System.tab.r794.full System.K N System.tab), (3348, System.tab.r720.full System.K N
  System.tab), (3351, System.tab.r725.full System.K N System.tab), (3352, System.tab.r733.full
  System.K N System.tab), (3353, System.tab.r740.full System.K N System.tab), (3355,
  System.tab.r726.full System.K N System.tab), (3356, System.tab.r721.full System.K N System.tab),
  (3359, System.tab.r730.full System.K N System.tab), (3360, System.tab.r736.full System.K N
  System.tab), (3366, System.tab.r717.full System.K N System.tab), (3371, System.tab.r734.full
  System.K N System.tab), (3384, System.tab.r782.full System.K N System.tab), (3397,
  System.tab.r789.full System.K N System.tab), (3411, System.tab.r923.full System.K N System.tab),
  (3412, System.tab.r924.full System.K N System.tab), (3413, System.tab.r928.full System.K N
  System.tab)]

theorem match2_3_ok : (Nat.beq (bitsOf match2_3) match2_3_bits &&
    matchPortion System.K N K M (digit16 map1) (renum K solPerm)
      (sol.f) match2_3) = true := by
  decide +kernel

theorem match2_3_vanish : RowsVanish bad System.value match2_3 :=
  ⟨System.r1087_vanishes, System.r1088_vanishes, System.r1142_vanishes, System.r801_vanishes,
  System.r809_vanishes, System.r812_vanishes, System.r890_vanishes, System.r755_vanishes,
  System.r811_vanishes, System.r819_vanishes, System.r788_vanishes, System.r810_vanishes,
  System.r753_vanishes, System.r754_vanishes, System.r786_vanishes, System.r808_vanishes,
  System.r744_vanishes, System.r743_vanishes, System.r747_vanishes, System.r752_vanishes,
  System.r750_vanishes, System.r719_vanishes, System.r825_vanishes, System.r805_vanishes,
  System.r806_vanishes, System.r821_vanishes, System.r814_vanishes, System.r836_vanishes,
  System.r803_vanishes, System.r802_vanishes, System.r822_vanishes, System.r798_vanishes,
  System.r741_vanishes, System.r751_vanishes, System.r731_vanishes, System.r795_vanishes,
  System.r737_vanishes, System.r796_vanishes, System.r746_vanishes, System.r732_vanishes,
  System.r745_vanishes, System.r722_vanishes, System.r794_vanishes, System.r720_vanishes,
  System.r725_vanishes, System.r733_vanishes, System.r740_vanishes, System.r726_vanishes,
  System.r721_vanishes, System.r730_vanishes, System.r736_vanishes, System.r717_vanishes,
  System.r734_vanishes, System.r782_vanishes, System.r789_vanishes, System.r923_vanishes,
  System.r924_vanishes, System.r928_vanishes, trivial⟩

theorem match2 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor (Nat.lor match2_0_bits match2_1_bits) (Nat.lor match2_2_bits match2_3_bits)) :=
  (((Bits.of_portion portion1 _ match2_0_ok (match2_0_vanish))).or
    ((Bits.of_portion portion1 _ match2_1_ok (match2_1_vanish)))).or
    (((Bits.of_portion portion1 _ match2_2_ok (match2_2_vanish))).or
    ((Bits.of_portion portion1 _ match2_3_ok (match2_3_vanish))))

end QED.FourLoop.LoopC.NumC.Solution
