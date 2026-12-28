/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System.Vanish1
public import QED.FourLoop.LoopC.NumC.Solution.SolData
public import QED.FourLoop.LoopB.RenumberText
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion1
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored relations and the certificates, part 1

The stored forms are those of the certificates of the file
`QED.FourLoop.LoopC.NumC.System.Vanish1` in the new order of the columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match1_0`
number_text match1_0_bits "
20011a0800000000000000120004000000000000000f00880060000000000000000000000000380c2020000200000000
00000000000000000000000000000000000000000000000000000000000000082801e010000000000000000000000040
0000000001000000000000000020000afe4000a000000000000000000000000000020000000000000000000000000060
000104000000000060000000000000000000000000000000400000000000000008000000000000000000000000000000
00000000301000000000000800400000000000000000000000000000000000000000000000000000000008040"

/-- Certificates with the numbers of their relations. -/
noncomputable def match1_0 : List (ℕ × Form) :=
  [(6, System.tab.r275.full System.K N System.tab), (15, System.tab.r303.full System.K N
  System.tab), (250, System.tab.r632.full System.K N System.tab), (263, System.tab.r657.full
  System.K N System.tab), (312, System.tab.r653.full System.K N System.tab), (320,
  System.tab.r591.full System.K N System.tab), (321, System.tab.r553.full System.K N System.tab),
  (479, System.tab.r618.full System.K N System.tab), (546, System.tab.r497.full System.K N
  System.tab), (673, System.tab.r487.full System.K N System.tab), (674, System.tab.r475.full
  System.K N System.tab), (718, System.tab.r629.full System.K N System.tab), (724,
  System.tab.r703.full System.K N System.tab), (745, System.tab.r642.full System.K N System.tab),
  (746, System.tab.r565.full System.K N System.tab), (853, System.tab.r597.full System.K N
  System.tab), (969, System.tab.r272.full System.K N System.tab), (971, System.tab.r667.full
  System.K N System.tab), (986, System.tab.r615.full System.K N System.tab), (989,
  System.tab.r584.full System.K N System.tab), (990, System.tab.r583.full System.K N System.tab),
  (991, System.tab.r650.full System.K N System.tab), (992, System.tab.r649.full System.K N
  System.tab), (993, System.tab.r582.full System.K N System.tab), (994, System.tab.r575.full
  System.K N System.tab), (995, System.tab.r572.full System.K N System.tab), (997,
  System.tab.r592.full System.K N System.tab), (999, System.tab.r554.full System.K N System.tab),
  (1017, System.tab.r522.full System.K N System.tab), (1084, System.tab.r570.full System.K N
  System.tab), (1130, System.tab.r643.full System.K N System.tab), (1224, System.tab.r663.full
  System.K N System.tab), (1233, System.tab.r537.full System.K N System.tab), (1234,
  System.tab.r566.full System.K N System.tab), (1235, System.tab.r585.full System.K N System.tab),
  (1236, System.tab.r571.full System.K N System.tab), (1247, System.tab.r641.full System.K N
  System.tab), (1249, System.tab.r480.full System.K N System.tab), (1255, System.tab.r637.full
  System.K N System.tab), (1541, System.tab.r492.full System.K N System.tab), (1561,
  System.tab.r666.full System.K N System.tab), (1569, System.tab.r702.full System.K N System.tab),
  (1574, System.tab.r573.full System.K N System.tab), (1575, System.tab.r552.full System.K N
  System.tab), (1583, System.tab.r574.full System.K N System.tab), (1584, System.tab.r551.full
  System.K N System.tab), (1585, System.tab.r369.full System.K N System.tab), (1689,
  System.tab.r493.full System.K N System.tab), (1690, System.tab.r481.full System.K N System.tab),
  (1703, System.tab.r625.full System.K N System.tab), (1707, System.tab.r694.full System.K N
  System.tab), (1716, System.tab.r363.full System.K N System.tab), (1717, System.tab.r545.full
  System.K N System.tab), (1718, System.tab.r477.full System.K N System.tab), (1719,
  System.tab.r470.full System.K N System.tab), (1782, System.tab.r684.full System.K N System.tab),
  (1797, System.tab.r550.full System.K N System.tab), (1800, System.tab.r640.full System.K N
  System.tab), (1863, System.tab.r633.full System.K N System.tab), (1869, System.tab.r544.full
  System.K N System.tab), (1871, System.tab.r337.full System.K N System.tab), (1872,
  System.tab.r333.full System.K N System.tab), (1876, System.tab.r542.full System.K N System.tab),
  (1889, System.tab.r671.full System.K N System.tab)]

theorem match1_0_ok : (Nat.beq (bitsOf match1_0) match1_0_bits &&
    matchPortion System.K N K M (digit16 map1) (renum K solPerm)
      (sol.f) match1_0) = true := by
  decide +kernel

theorem match1_0_vanish : RowsVanish bad System.value match1_0 :=
  ⟨System.r275_vanishes, System.r303_vanishes, System.r632_vanishes, System.r657_vanishes,
  System.r653_vanishes, System.r591_vanishes, System.r553_vanishes, System.r618_vanishes,
  System.r497_vanishes, System.r487_vanishes, System.r475_vanishes, System.r629_vanishes,
  System.r703_vanishes, System.r642_vanishes, System.r565_vanishes, System.r597_vanishes,
  System.r272_vanishes, System.r667_vanishes, System.r615_vanishes, System.r584_vanishes,
  System.r583_vanishes, System.r650_vanishes, System.r649_vanishes, System.r582_vanishes,
  System.r575_vanishes, System.r572_vanishes, System.r592_vanishes, System.r554_vanishes,
  System.r522_vanishes, System.r570_vanishes, System.r643_vanishes, System.r663_vanishes,
  System.r537_vanishes, System.r566_vanishes, System.r585_vanishes, System.r571_vanishes,
  System.r641_vanishes, System.r480_vanishes, System.r637_vanishes, System.r492_vanishes,
  System.r666_vanishes, System.r702_vanishes, System.r573_vanishes, System.r552_vanishes,
  System.r574_vanishes, System.r551_vanishes, System.r369_vanishes, System.r493_vanishes,
  System.r481_vanishes, System.r625_vanishes, System.r694_vanishes, System.r363_vanishes,
  System.r545_vanishes, System.r477_vanishes, System.r470_vanishes, System.r684_vanishes,
  System.r550_vanishes, System.r640_vanishes, System.r633_vanishes, System.r544_vanishes,
  System.r337_vanishes, System.r333_vanishes, System.r542_vanishes, System.r671_vanishes, trivial⟩

-- the numbers of the certificates in the list `match1_1`
number_text match1_1_bits "
3060008800000100038000220bc0000000200080000000000008000ec400000006f20400006480040003200000000100
80c000000080002404000000010000000006000000000000800000003000000000200000000000000060000000000800
000003a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
00000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match1_1 : List (ℕ × Form) :=
  [(1913, System.tab.r639.full System.K N System.tab), (1915, System.tab.r541.full System.K N
  System.tab), (1916, System.tab.r540.full System.K N System.tab), (1917, System.tab.r543.full
  System.K N System.tab), (1951, System.tab.r460.full System.K N System.tab), (1993,
  System.tab.r646.full System.K N System.tab), (1994, System.tab.r645.full System.K N System.tab),
  (2057, System.tab.r603.full System.K N System.tab), (2096, System.tab.r277.full System.K N
  System.tab), (2097, System.tab.r276.full System.K N System.tab), (2131, System.tab.r564.full
  System.K N System.tab), (2181, System.tab.r377.full System.K N System.tab), (2182,
  System.tab.r370.full System.K N System.tab), (2220, System.tab.r465.full System.K N System.tab),
  (2254, System.tab.r459.full System.K N System.tab), (2262, System.tab.r394.full System.K N
  System.tab), (2265, System.tab.r339.full System.K N System.tab), (2283, System.tab.r327.full
  System.K N System.tab), (2314, System.tab.r349.full System.K N System.tab), (2315,
  System.tab.r347.full System.K N System.tab), (2323, System.tab.r648.full System.K N System.tab),
  (2332, System.tab.r707.full System.K N System.tab), (2369, System.tab.r274.full System.K N
  System.tab), (2372, System.tab.r614.full System.K N System.tab), (2373, System.tab.r705.full
  System.K N System.tab), (2390, System.tab.r461.full System.K N System.tab), (2403,
  System.tab.r519.full System.K N System.tab), (2406, System.tab.r512.full System.K N System.tab),
  (2409, System.tab.r336.full System.K N System.tab), (2410, System.tab.r334.full System.K N
  System.tab), (2430, System.tab.r446.full System.K N System.tab), (2437, System.tab.r516.full
  System.K N System.tab), (2440, System.tab.r490.full System.K N System.tab), (2441,
  System.tab.r476.full System.K N System.tab), (2442, System.tab.r478.full System.K N System.tab),
  (2443, System.tab.r467.full System.K N System.tab), (2445, System.tab.r469.full System.K N
  System.tab), (2446, System.tab.r466.full System.K N System.tab), (2478, System.tab.r448.full
  System.K N System.tab), (2482, System.tab.r524.full System.K N System.tab), (2483,
  System.tab.r511.full System.K N System.tab), (2485, System.tab.r704.full System.K N System.tab),
  (2486, System.tab.r393.full System.K N System.tab), (2487, System.tab.r708.full System.K N
  System.tab), (2503, System.tab.r610.full System.K N System.tab), (2555, System.tab.r418.full
  System.K N System.tab), (2569, System.tab.r315.full System.K N System.tab), (2602,
  System.tab.r606.full System.K N System.tab), (2603, System.tab.r622.full System.K N System.tab),
  (2604, System.tab.r662.full System.K N System.tab), (2605, System.tab.r510.full System.K N
  System.tab), (2607, System.tab.r508.full System.K N System.tab), (2613, System.tab.r415.full
  System.K N System.tab), (2617, System.tab.r607.full System.K N System.tab), (2635,
  System.tab.r609.full System.K N System.tab), (2636, System.tab.r608.full System.K N System.tab),
  (2637, System.tab.r696.full System.K N System.tab), (2652, System.tab.r313.full System.K N
  System.tab), (2679, System.tab.r604.full System.K N System.tab), (2683, System.tab.r535.full
  System.K N System.tab), (2697, System.tab.r499.full System.K N System.tab), (2698,
  System.tab.r673.full System.K N System.tab), (2704, System.tab.r626.full System.K N System.tab),
  (2705, System.tab.r384.full System.K N System.tab)]

theorem match1_1_ok : (Nat.beq (bitsOf match1_1) match1_1_bits &&
    matchPortion System.K N K M (digit16 map1) (renum K solPerm)
      (sol.f) match1_1) = true := by
  decide +kernel

theorem match1_1_vanish : RowsVanish bad System.value match1_1 :=
  ⟨System.r639_vanishes, System.r541_vanishes, System.r540_vanishes, System.r543_vanishes,
  System.r460_vanishes, System.r646_vanishes, System.r645_vanishes, System.r603_vanishes,
  System.r277_vanishes, System.r276_vanishes, System.r564_vanishes, System.r377_vanishes,
  System.r370_vanishes, System.r465_vanishes, System.r459_vanishes, System.r394_vanishes,
  System.r339_vanishes, System.r327_vanishes, System.r349_vanishes, System.r347_vanishes,
  System.r648_vanishes, System.r707_vanishes, System.r274_vanishes, System.r614_vanishes,
  System.r705_vanishes, System.r461_vanishes, System.r519_vanishes, System.r512_vanishes,
  System.r336_vanishes, System.r334_vanishes, System.r446_vanishes, System.r516_vanishes,
  System.r490_vanishes, System.r476_vanishes, System.r478_vanishes, System.r467_vanishes,
  System.r469_vanishes, System.r466_vanishes, System.r448_vanishes, System.r524_vanishes,
  System.r511_vanishes, System.r704_vanishes, System.r393_vanishes, System.r708_vanishes,
  System.r610_vanishes, System.r418_vanishes, System.r315_vanishes, System.r606_vanishes,
  System.r622_vanishes, System.r662_vanishes, System.r510_vanishes, System.r508_vanishes,
  System.r415_vanishes, System.r607_vanishes, System.r609_vanishes, System.r608_vanishes,
  System.r696_vanishes, System.r313_vanishes, System.r604_vanishes, System.r535_vanishes,
  System.r499_vanishes, System.r673_vanishes, System.r626_vanishes, System.r384_vanishes, trivial⟩

-- the numbers of the certificates in the list `match1_2`
number_text match1_2_bits "
1751010e14002820200000000010000001fb00180020600040080000800008040180340c087023f9a400000400800200
c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
00000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match1_2 : List (ℕ × Form) :=
  [(2706, System.tab.r367.full System.K N System.tab), (2707, System.tab.r335.full System.K N
  System.tab), (2717, System.tab.r309.full System.K N System.tab), (2731, System.tab.r419.full
  System.K N System.tab), (2742, System.tab.r668.full System.K N System.tab), (2766,
  System.tab.r701.full System.K N System.tab), (2769, System.tab.r588.full System.K N System.tab),
  (2771, System.tab.r627.full System.K N System.tab), (2772, System.tab.r683.full System.K N
  System.tab), (2775, System.tab.r382.full System.K N System.tab), (2776, System.tab.r680.full
  System.K N System.tab), (2777, System.tab.r679.full System.K N System.tab), (2778,
  System.tab.r687.full System.K N System.tab), (2779, System.tab.r518.full System.K N System.tab),
  (2780, System.tab.r374.full System.K N System.tab), (2781, System.tab.r352.full System.K N
  System.tab), (2785, System.tab.r613.full System.K N System.tab), (2792, System.tab.r682.full
  System.K N System.tab), (2793, System.tab.r513.full System.K N System.tab), (2794,
  System.tab.r521.full System.K N System.tab), (2799, System.tab.r450.full System.K N System.tab),
  (2806, System.tab.r485.full System.K N System.tab), (2807, System.tab.r312.full System.K N
  System.tab), (2814, System.tab.r396.full System.K N System.tab), (2816, System.tab.r489.full
  System.K N System.tab), (2817, System.tab.r311.full System.K N System.tab), (2827,
  System.tab.r677.full System.K N System.tab), (2828, System.tab.r676.full System.K N System.tab),
  (2838, System.tab.r698.full System.K N System.tab), (2847, System.tab.r343.full System.K N
  System.tab), (2867, System.tab.r372.full System.K N System.tab), (2887, System.tab.r589.full
  System.K N System.tab), (2898, System.tab.r587.full System.K N System.tab), (2913,
  System.tab.r638.full System.K N System.tab), (2914, System.tab.r520.full System.K N System.tab),
  (2921, System.tab.r441.full System.K N System.tab), (2935, System.tab.r325.full System.K N
  System.tab), (2936, System.tab.r590.full System.K N System.tab), (2948, System.tab.r366.full
  System.K N System.tab), (2949, System.tab.r294.full System.K N System.tab), (2951,
  System.tab.r636.full System.K N System.tab), (2952, System.tab.r525.full System.K N System.tab),
  (2953, System.tab.r559.full System.K N System.tab), (2954, System.tab.r383.full System.K N
  System.tab), (2955, System.tab.r562.full System.K N System.tab), (2956, System.tab.r322.full
  System.K N System.tab), (2984, System.tab.r307.full System.K N System.tab), (3025,
  System.tab.r507.full System.K N System.tab), (3033, System.tab.r360.full System.K N System.tab),
  (3039, System.tab.r706.full System.K N System.tab), (3041, System.tab.r688.full System.K N
  System.tab), (3054, System.tab.r563.full System.K N System.tab), (3056, System.tab.r628.full
  System.K N System.tab), (3061, System.tab.r392.full System.K N System.tab), (3062,
  System.tab.r514.full System.K N System.tab), (3063, System.tab.r505.full System.K N System.tab),
  (3068, System.tab.r321.full System.K N System.tab), (3076, System.tab.r672.full System.K N
  System.tab), (3080, System.tab.r323.full System.K N System.tab), (3082, System.tab.r326.full
  System.K N System.tab), (3084, System.tab.r320.full System.K N System.tab), (3085,
  System.tab.r331.full System.K N System.tab), (3086, System.tab.r324.full System.K N System.tab),
  (3088, System.tab.r463.full System.K N System.tab)]

theorem match1_2_ok : (Nat.beq (bitsOf match1_2) match1_2_bits &&
    matchPortion System.K N K M (digit16 map1) (renum K solPerm)
      (sol.f) match1_2) = true := by
  decide +kernel

theorem match1_2_vanish : RowsVanish bad System.value match1_2 :=
  ⟨System.r367_vanishes, System.r335_vanishes, System.r309_vanishes, System.r419_vanishes,
  System.r668_vanishes, System.r701_vanishes, System.r588_vanishes, System.r627_vanishes,
  System.r683_vanishes, System.r382_vanishes, System.r680_vanishes, System.r679_vanishes,
  System.r687_vanishes, System.r518_vanishes, System.r374_vanishes, System.r352_vanishes,
  System.r613_vanishes, System.r682_vanishes, System.r513_vanishes, System.r521_vanishes,
  System.r450_vanishes, System.r485_vanishes, System.r312_vanishes, System.r396_vanishes,
  System.r489_vanishes, System.r311_vanishes, System.r677_vanishes, System.r676_vanishes,
  System.r698_vanishes, System.r343_vanishes, System.r372_vanishes, System.r589_vanishes,
  System.r587_vanishes, System.r638_vanishes, System.r520_vanishes, System.r441_vanishes,
  System.r325_vanishes, System.r590_vanishes, System.r366_vanishes, System.r294_vanishes,
  System.r636_vanishes, System.r525_vanishes, System.r559_vanishes, System.r383_vanishes,
  System.r562_vanishes, System.r322_vanishes, System.r307_vanishes, System.r507_vanishes,
  System.r360_vanishes, System.r706_vanishes, System.r688_vanishes, System.r563_vanishes,
  System.r628_vanishes, System.r392_vanishes, System.r514_vanishes, System.r505_vanishes,
  System.r321_vanishes, System.r672_vanishes, System.r323_vanishes, System.r326_vanishes,
  System.r320_vanishes, System.r331_vanishes, System.r324_vanishes, System.r463_vanishes, trivial⟩

-- the numbers of the certificates in the list `match1_3`
number_text match1_3_bits "
4093403847026420c221300000030800c000010400000002106047410308314008044020002b80000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match1_3 : List (ℕ × Form) :=
  [(3103, System.tab.r385.full System.K N System.tab), (3104, System.tab.r416.full System.K N
  System.tab), (3105, System.tab.r353.full System.K N System.tab), (3107, System.tab.r611.full
  System.K N System.tab), (3109, System.tab.r527.full System.K N System.tab), (3125,
  System.tab.r395.full System.K N System.tab), (3134, System.tab.r430.full System.K N System.tab),
  (3138, System.tab.r308.full System.K N System.tab), (3147, System.tab.r344.full System.K N
  System.tab), (3158, System.tab.r354.full System.K N System.tab), (3160, System.tab.r345.full
  System.K N System.tab), (3164, System.tab.r495.full System.K N System.tab), (3165,
  System.tab.r483.full System.K N System.tab), (3171, System.tab.r664.full System.K N System.tab),
  (3176, System.tab.r340.full System.K N System.tab), (3177, System.tab.r341.full System.K N
  System.tab), (3184, System.tab.r484.full System.K N System.tab), (3190, System.tab.r414.full
  System.K N System.tab), (3192, System.tab.r388.full System.K N System.tab), (3193,
  System.tab.r531.full System.K N System.tab), (3194, System.tab.r517.full System.K N System.tab),
  (3198, System.tab.r452.full System.K N System.tab), (3205, System.tab.r560.full System.K N
  System.tab), (3206, System.tab.r412.full System.K N System.tab), (3212, System.tab.r670.full
  System.K N System.tab), (3217, System.tab.r494.full System.K N System.tab), (3250,
  System.tab.r669.full System.K N System.tab), (3256, System.tab.r713.full System.K N System.tab),
  (3278, System.tab.r411.full System.K N System.tab), (3279, System.tab.r690.full System.K N
  System.tab), (3291, System.tab.r451.full System.K N System.tab), (3296, System.tab.r399.full
  System.K N System.tab), (3297, System.tab.r405.full System.K N System.tab), (3324,
  System.tab.r410.full System.K N System.tab), (3325, System.tab.r435.full System.K N System.tab),
  (3328, System.tab.r381.full System.K N System.tab), (3333, System.tab.r436.full System.K N
  System.tab), (3337, System.tab.r433.full System.K N System.tab), (3342, System.tab.r712.full
  System.K N System.tab), (3343, System.tab.r710.full System.K N System.tab), (3349,
  System.tab.r472.full System.K N System.tab), (3354, System.tab.r397.full System.K N System.tab),
  (3357, System.tab.r715.full System.K N System.tab), (3358, System.tab.r409.full System.K N
  System.tab), (3361, System.tab.r711.full System.K N System.tab), (3368, System.tab.r402.full
  System.K N System.tab), (3369, System.tab.r407.full System.K N System.tab), (3370,
  System.tab.r403.full System.K N System.tab), (3374, System.tab.r406.full System.K N System.tab),
  (3379, System.tab.r425.full System.K N System.tab), (3380, System.tab.r423.full System.K N
  System.tab), (3381, System.tab.r424.full System.K N System.tab), (3390, System.tab.r709.full
  System.K N System.tab), (3392, System.tab.r362.full System.K N System.tab), (3393,
  System.tab.r612.full System.K N System.tab), (3396, System.tab.r665.full System.K N System.tab),
  (3399, System.tab.r473.full System.K N System.tab), (3406, System.tab.r380.full System.K N
  System.tab)]

theorem match1_3_ok : (Nat.beq (bitsOf match1_3) match1_3_bits &&
    matchPortion System.K N K M (digit16 map1) (renum K solPerm)
      (sol.f) match1_3) = true := by
  decide +kernel

theorem match1_3_vanish : RowsVanish bad System.value match1_3 :=
  ⟨System.r385_vanishes, System.r416_vanishes, System.r353_vanishes, System.r611_vanishes,
  System.r527_vanishes, System.r395_vanishes, System.r430_vanishes, System.r308_vanishes,
  System.r344_vanishes, System.r354_vanishes, System.r345_vanishes, System.r495_vanishes,
  System.r483_vanishes, System.r664_vanishes, System.r340_vanishes, System.r341_vanishes,
  System.r484_vanishes, System.r414_vanishes, System.r388_vanishes, System.r531_vanishes,
  System.r517_vanishes, System.r452_vanishes, System.r560_vanishes, System.r412_vanishes,
  System.r670_vanishes, System.r494_vanishes, System.r669_vanishes, System.r713_vanishes,
  System.r411_vanishes, System.r690_vanishes, System.r451_vanishes, System.r399_vanishes,
  System.r405_vanishes, System.r410_vanishes, System.r435_vanishes, System.r381_vanishes,
  System.r436_vanishes, System.r433_vanishes, System.r712_vanishes, System.r710_vanishes,
  System.r472_vanishes, System.r397_vanishes, System.r715_vanishes, System.r409_vanishes,
  System.r711_vanishes, System.r402_vanishes, System.r407_vanishes, System.r403_vanishes,
  System.r406_vanishes, System.r425_vanishes, System.r423_vanishes, System.r424_vanishes,
  System.r709_vanishes, System.r362_vanishes, System.r612_vanishes, System.r665_vanishes,
  System.r473_vanishes, System.r380_vanishes, trivial⟩

theorem match1 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor (Nat.lor match1_0_bits match1_1_bits) (Nat.lor match1_2_bits match1_3_bits)) :=
  (((Bits.of_portion portion1 _ match1_0_ok (match1_0_vanish))).or
    ((Bits.of_portion portion1 _ match1_1_ok (match1_1_vanish)))).or
    (((Bits.of_portion portion1 _ match1_2_ok (match1_2_vanish))).or
    ((Bits.of_portion portion1 _ match1_3_ok (match1_3_vanish))))

end QED.FourLoop.LoopC.NumC.Solution
