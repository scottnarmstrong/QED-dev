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
# The stored relations and the certificates, part 10

The stored forms are those of the certificates of the file
`QED.FourLoop.LoopC.NumC.System2.Vanish1` in the new order of the columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match10_0`
number_text match10_0_bits "
8000400100000004400040000002020016000a08040000100000070210000000000000000000008000000000000000c2
002004000000000000306000000000000000e10000000000000000022000010038000001000080000000000000040080
080000001001001000022000800000002000080000000000000e00100000000004102000000000000002000000000100
0000000000000000000000000008000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match10_0 : List (ℕ × Form) :=
  [(27, System2.tab.x330.full System2.K N System2.tab), (144, System2.tab.x333.full System2.K N
  System2.tab), (185, System2.tab.x416.full System2.K N System2.tab), (245, System2.tab.x428.full
  System2.K N System2.tab), (252, System2.tab.x355.full System2.K N System2.tab), (258,
  System2.tab.x420.full System2.K N System2.tab), (300, System2.tab.r4149.full System2.K N
  System2.tab), (313, System2.tab.x359.full System2.K N System2.tab), (314, System2.tab.x328.full
  System2.K N System2.tab), (315, System2.tab.x327.full System2.K N System2.tab), (371,
  System2.tab.r4140.full System2.K N System2.tab), (389, System2.tab.x436.full System2.K N
  System2.tab), (423, System2.tab.x354.full System2.K N System2.tab), (437, System2.tab.x352.full
  System2.K N System2.tab), (441, System2.tab.r3992.full System2.K N System2.tab), (460,
  System2.tab.r3929.full System2.K N System2.tab), (472, System2.tab.x412.full System2.K N
  System2.tab), (484, System2.tab.x331.full System2.K N System2.tab), (515, System2.tab.x409.full
  System2.K N System2.tab), (527, System2.big.x334.full System2.K N System2.big), (538,
  System2.tab.x440.full System2.K N System2.tab), (599, System2.tab.x369.full System2.K N
  System2.tab), (616, System2.tab.r4119.full System2.K N System2.tab), (643, System2.tab.x446.full
  System2.K N System2.tab), (644, System2.tab.r4238.full System2.K N System2.tab), (645,
  System2.tab.r3990.full System2.K N System2.tab), (656, System2.tab.r3917.full System2.K N
  System2.tab), (677, System2.tab.x422.full System2.K N System2.tab), (681, System2.tab.x398.full
  System2.K N System2.tab), (752, System2.tab.x386.full System2.K N System2.tab), (757,
  System2.tab.x413.full System2.K N System2.tab), (758, System2.tab.x408.full System2.K N
  System2.tab), (759, System2.tab.x410.full System2.K N System2.tab), (821, System2.tab.x445.full
  System2.K N System2.tab), (822, System2.tab.x380.full System2.K N System2.tab), (828,
  System2.tab.x347.full System2.K N System2.tab), (829, System2.tab.x382.full System2.K N
  System2.tab), (882, System2.tab.x448.full System2.K N System2.tab), (893, System2.tab.x400.full
  System2.K N System2.tab), (905, System2.tab.r4218.full System2.K N System2.tab), (910,
  System2.tab.r3919.full System2.K N System2.tab), (911, System2.tab.r3930.full System2.K N
  System2.tab), (975, System2.tab.x379.full System2.K N System2.tab), (1060, System2.tab.x332.full
  System2.K N System2.tab), (1065, System2.tab.x387.full System2.K N System2.tab), (1072,
  System2.tab.x367.full System2.K N System2.tab), (1073, System2.tab.x389.full System2.K N
  System2.tab), (1074, System2.tab.x362.full System2.K N System2.tab), (1100,
  System2.tab.x381.full System2.K N System2.tab), (1122, System2.big.r1492.full System2.K N
  System2.big), (1131, System2.tab.x350.full System2.K N System2.tab), (1137,
  System2.tab.x392.full System2.K N System2.tab), (1139, System2.tab.x449.full System2.K N
  System2.tab), (1153, System2.tab.x351.full System2.K N System2.tab), (1154,
  System2.tab.x399.full System2.K N System2.tab), (1156, System2.tab.r4106.full System2.K N
  System2.tab), (1169, System2.tab.r4217.full System2.K N System2.tab), (1177,
  System2.tab.r3936.full System2.K N System2.tab), (1206, System2.tab.x411.full System2.K N
  System2.tab), (1222, System2.tab.x385.full System2.K N System2.tab), (1226,
  System2.tab.x360.full System2.K N System2.tab), (1256, System2.big.r2654.full System2.K N
  System2.big), (1270, System2.tab.x439.full System2.K N System2.tab), (1287,
  System2.tab.x388.full System2.K N System2.tab)]

theorem match10_0_ok : (Nat.beq (bitsOf match10_0) match10_0_bits &&
    matchPortion System2.K N K M (digit16 map2) (renum K solPerm)
      (sol.f) match10_0) = true := by
  decide +kernel

theorem match10_0_vanish : RowsVanish bad System2.value match10_0 :=
  ⟨System2.x330_vanishes, System2.x333_vanishes, System2.x416_vanishes, System2.x428_vanishes,
  System2.x355_vanishes, System2.x420_vanishes, System2.r4149_vanishes, System2.x359_vanishes,
  System2.x328_vanishes, System2.x327_vanishes, System2.r4140_vanishes, System2.x436_vanishes,
  System2.x354_vanishes, System2.x352_vanishes, System2.r3992_vanishes, System2.r3929_vanishes,
  System2.x412_vanishes, System2.x331_vanishes, System2.x409_vanishes, System2.x334_vanishes,
  System2.x440_vanishes, System2.x369_vanishes, System2.r4119_vanishes, System2.x446_vanishes,
  System2.r4238_vanishes, System2.r3990_vanishes, System2.r3917_vanishes, System2.x422_vanishes,
  System2.x398_vanishes, System2.x386_vanishes, System2.x413_vanishes, System2.x408_vanishes,
  System2.x410_vanishes, System2.x445_vanishes, System2.x380_vanishes, System2.x347_vanishes,
  System2.x382_vanishes, System2.x448_vanishes, System2.x400_vanishes, System2.r4218_vanishes,
  System2.r3919_vanishes, System2.r3930_vanishes, System2.x379_vanishes, System2.x332_vanishes,
  System2.x387_vanishes, System2.x367_vanishes, System2.x389_vanishes, System2.x362_vanishes,
  System2.x381_vanishes, System2.r1492_vanishes, System2.x350_vanishes, System2.x392_vanishes,
  System2.x449_vanishes, System2.x351_vanishes, System2.x399_vanishes, System2.r4106_vanishes,
  System2.r4217_vanishes, System2.r3936_vanishes, System2.x411_vanishes, System2.x385_vanishes,
  System2.x360_vanishes, System2.r2654_vanishes, System2.x439_vanishes, System2.x388_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match10_1`
number_text match10_1_bits "
200200000000000000000000000000000000000000000000000800000000000000000000000000002800008000000400
000000200004000000000026000000000210000008000000021000000000000000050080002000048001100000000000
058000440011008800000000800000000000000000000000000000000000000000000000000a00000000201000000000
028000000400000400000000000406a80124001000030064040800002400000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
0000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match10_1 : List (ℕ × Form) :=
  [(1322, System2.tab.x358.full System2.K N System2.tab), (1325, System2.tab.x376.full System2.K N
  System2.tab), (1347, System2.tab.x371.full System2.K N System2.tab), (1354,
  System2.tab.x444.full System2.K N System2.tab), (1362, System2.tab.r3921.full System2.K N
  System2.tab), (1365, System2.tab.x429.full System2.K N System2.tab), (1366,
  System2.tab.r3923.full System2.K N System2.tab), (1376, System2.tab.x363.full System2.K N
  System2.tab), (1377, System2.tab.x345.full System2.K N System2.tab), (1396,
  System2.tab.r3911.full System2.K N System2.tab), (1410, System2.tab.x423.full System2.K N
  System2.tab), (1413, System2.tab.x438.full System2.K N System2.tab), (1416,
  System2.tab.x418.full System2.K N System2.tab), (1427, System2.tab.x437.full System2.K N
  System2.tab), (1429, System2.big.x361.full System2.K N System2.big), (1431,
  System2.tab.x426.full System2.K N System2.tab), (1433, System2.tab.x393.full System2.K N
  System2.tab), (1434, System2.tab.x441.full System2.K N System2.tab), (1442,
  System2.tab.x378.full System2.K N System2.tab), (1490, System2.tab.x375.full System2.K N
  System2.tab), (1514, System2.tab.r3939.full System2.K N System2.tab), (1543,
  System2.tab.x374.full System2.K N System2.tab), (1545, System2.tab.r3915.full System2.K N
  System2.tab), (1588, System2.tab.x346.full System2.K N System2.tab), (1597,
  System2.big.x357.full System2.K N System2.big), (1633, System2.tab.x434.full System2.K N
  System2.tab), (1635, System2.tab.x372.full System2.K N System2.tab), (1839,
  System2.tab.r4172.full System2.K N System2.tab), (1875, System2.tab.x383.full System2.K N
  System2.tab), (1879, System2.tab.x370.full System2.K N System2.tab), (1888,
  System2.tab.x335.full System2.K N System2.tab), (1892, System2.tab.x373.full System2.K N
  System2.tab), (1906, System2.tab.x404.full System2.K N System2.tab), (1910,
  System2.tab.x377.full System2.K N System2.tab), (1927, System2.tab.x396.full System2.K N
  System2.tab), (1928, System2.tab.x424.full System2.K N System2.tab), (1930,
  System2.tab.x395.full System2.K N System2.tab), (1980, System2.tab.r3938.full System2.K N
  System2.tab), (1984, System2.tab.x403.full System2.K N System2.tab), (1999,
  System2.tab.x401.full System2.K N System2.tab), (2002, System2.tab.x394.full System2.K N
  System2.tab), (2021, System2.tab.x340.full System2.K N System2.tab), (2039,
  System2.tab.x339.full System2.K N System2.tab), (2048, System2.tab.x430.full System2.K N
  System2.tab), (2050, System2.tab.x406.full System2.K N System2.tab), (2116,
  System2.tab.x414.full System2.K N System2.tab), (2121, System2.big.x356.full System2.K N
  System2.big), (2155, System2.tab.x431.full System2.K N System2.tab), (2180,
  System2.tab.x329.full System2.K N System2.tab), (2185, System2.tab.x336.full System2.K N
  System2.tab), (2225, System2.tab.x341.full System2.K N System2.tab), (2226,
  System2.tab.x384.full System2.K N System2.tab), (2229, System2.tab.x397.full System2.K N
  System2.tab), (2274, System2.tab.x342.full System2.K N System2.tab), (2293,
  System2.tab.x349.full System2.K N System2.tab), (2330, System2.tab.x343.full System2.K N
  System2.tab), (2359, System2.tab.x390.full System2.K N System2.tab), (2379,
  System2.tab.x435.full System2.K N System2.tab), (2381, System2.tab.x364.full System2.K N
  System2.tab), (2499, System2.tab.x344.full System2.K N System2.tab), (2689,
  System2.big.x353.full System2.K N System2.big), (2701, System2.tab.x338.full System2.K N
  System2.tab)]

theorem match10_1_ok : (Nat.beq (bitsOf match10_1) match10_1_bits &&
    matchPortion System2.K N K M (digit16 map2) (renum K solPerm)
      (sol.f) match10_1) = true := by
  decide +kernel

theorem match10_1_vanish : RowsVanish bad System2.value match10_1 :=
  ⟨System2.x358_vanishes, System2.x376_vanishes, System2.x371_vanishes, System2.x444_vanishes,
  System2.r3921_vanishes, System2.x429_vanishes, System2.r3923_vanishes, System2.x363_vanishes,
  System2.x345_vanishes, System2.r3911_vanishes, System2.x423_vanishes, System2.x438_vanishes,
  System2.x418_vanishes, System2.x437_vanishes, System2.x361_vanishes, System2.x426_vanishes,
  System2.x393_vanishes, System2.x441_vanishes, System2.x378_vanishes, System2.x375_vanishes,
  System2.r3939_vanishes, System2.x374_vanishes, System2.r3915_vanishes, System2.x346_vanishes,
  System2.x357_vanishes, System2.x434_vanishes, System2.x372_vanishes, System2.r4172_vanishes,
  System2.x383_vanishes, System2.x370_vanishes, System2.x335_vanishes, System2.x373_vanishes,
  System2.x404_vanishes, System2.x377_vanishes, System2.x396_vanishes, System2.x424_vanishes,
  System2.x395_vanishes, System2.r3938_vanishes, System2.x403_vanishes, System2.x401_vanishes,
  System2.x394_vanishes, System2.x340_vanishes, System2.x339_vanishes, System2.x430_vanishes,
  System2.x406_vanishes, System2.x414_vanishes, System2.x356_vanishes, System2.x431_vanishes,
  System2.x329_vanishes, System2.x336_vanishes, System2.x341_vanishes, System2.x384_vanishes,
  System2.x397_vanishes, System2.x342_vanishes, System2.x349_vanishes, System2.x343_vanishes,
  System2.x390_vanishes, System2.x435_vanishes, System2.x364_vanishes, System2.x344_vanishes,
  System2.x353_vanishes, System2.x338_vanishes, trivial⟩

theorem match10 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor match10_0_bits match10_1_bits) :=
  ((Bits.of_portion portion2 _ match10_0_ok (match10_0_vanish))).or
    ((Bits.of_portion portion2 _ match10_1_ok (match10_1_vanish)))

end QED.FourLoop.LoopC.NumC.Solution
