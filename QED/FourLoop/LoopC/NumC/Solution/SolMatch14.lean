/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System3.Vanish2
public import QED.FourLoop.LoopC.NumC.Solution.SolData
public import QED.FourLoop.LoopB.RenumberText
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion3
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored relations and the certificates, part 14

The stored forms are those of the certificates of the file
`QED.FourLoop.LoopC.NumC.System3.Vanish2` in the new order of the columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match14_0`
number_text match14_0_bits "
32002002c00020080009f80c000000400000000000000000800000000000002840000000800000000000000000000000
00000800000000000000000000000100202e000000000001000000000000000010240000080603206200000000000000
000400080000000200000000000000001000f9130009000850003"

/-- Certificates with the numbers of their relations. -/
noncomputable def match14_0 : List (ℕ × Form) :=
  [(0, System3.tab.x459.full System3.K N System3.tab), (1, System3.tab.x495.full System3.K N
  System3.tab), (16, System3.tab.x457.full System3.K N System3.tab), (18, System3.tab.x513.full
  System3.K N System3.tab), (23, System3.tab.x89.full System3.K N System3.tab), (36,
  System3.tab.x533.full System3.K N System3.tab), (39, System3.tab.x107.full System3.K N
  System3.tab), (52, System3.tab.x56.full System3.K N System3.tab), (53, System3.tab.x55.full
  System3.K N System3.tab), (56, System3.tab.x53.full System3.K N System3.tab), (60,
  System3.tab.x220.full System3.K N System3.tab), (63, System3.tab.x222.full System3.K N
  System3.tab), (64, System3.tab.x231.full System3.K N System3.tab), (65, System3.tab.x232.full
  System3.K N System3.tab), (66, System3.tab.x320.full System3.K N System3.tab), (67,
  System3.tab.x52.full System3.K N System3.tab), (80, System3.tab.x225.full System3.K N
  System3.tab), (149, System3.tab.x257.full System3.K N System3.tab), (183, System3.tab.x322.full
  System3.K N System3.tab), (198, System3.tab.x486.full System3.K N System3.tab), (269,
  System3.tab.x470.full System3.K N System3.tab), (273, System3.tab.x196.full System3.K N
  System3.tab), (274, System3.tab.x556.full System3.K N System3.tab), (281, System3.tab.x488.full
  System3.K N System3.tab), (284, System3.tab.x478.full System3.K N System3.tab), (285,
  System3.tab.x450.full System3.K N System3.tab), (293, System3.tab.x469.full System3.K N
  System3.tab), (294, System3.tab.x466.full System3.K N System3.tab), (303, System3.tab.x550.full
  System3.K N System3.tab), (326, System3.tab.x324.full System3.K N System3.tab), (329,
  System3.tab.x249.full System3.K N System3.tab), (336, System3.tab.x465.full System3.K N
  System3.tab), (404, System3.tab.x263.full System3.K N System3.tab), (453, System3.tab.x568.full
  System3.K N System3.tab), (454, System3.tab.x564.full System3.K N System3.tab), (455,
  System3.tab.x557.full System3.K N System3.tab), (457, System3.tab.x555.full System3.K N
  System3.tab), (465, System3.tab.x325.full System3.K N System3.tab), (476, System3.tab.x259.full
  System3.K N System3.tab), (575, System3.tab.x158.full System3.K N System3.tab), (691,
  System3.tab.x479.full System3.K N System3.tab), (722, System3.tab.x481.full System3.K N
  System3.tab), (727, System3.tab.x468.full System3.K N System3.tab), (729, System3.tab.x125.full
  System3.K N System3.tab), (787, System3.tab.x177.full System3.K N System3.tab), (858,
  System3.tab.x88.full System3.K N System3.tab), (886, System3.tab.x120.full System3.K N
  System3.tab), (887, System3.tab.x119.full System3.K N System3.tab), (895, System3.tab.x504.full
  System3.K N System3.tab), (896, System3.tab.x562.full System3.K N System3.tab), (897,
  System3.tab.x563.full System3.K N System3.tab), (898, System3.tab.x559.full System3.K N
  System3.tab), (899, System3.tab.x558.full System3.K N System3.tab), (900, System3.tab.x566.full
  System3.K N System3.tab), (903, System3.tab.x219.full System3.K N System3.tab), (919,
  System3.tab.x547.full System3.K N System3.tab), (929, System3.tab.x199.full System3.K N
  System3.tab), (946, System3.tab.x451.full System3.K N System3.tab), (947, System3.tab.x477.full
  System3.K N System3.tab), (949, System3.tab.x458.full System3.K N System3.tab), (961,
  System3.tab.x508.full System3.K N System3.tab), (973, System3.tab.x129.full System3.K N
  System3.tab), (976, System3.tab.x245.full System3.K N System3.tab), (977, System3.tab.x67.full
  System3.K N System3.tab)]

theorem match14_0_ok : (Nat.beq (bitsOf match14_0) match14_0_bits &&
    matchPortion System3.K N K M (digit16 map3) (renum K solPerm)
      (sol.f) match14_0) = true := by
  decide +kernel

theorem match14_0_vanish : RowsVanish bad System3.value match14_0 :=
  ⟨System3.x459_vanishes, System3.x495_vanishes, System3.x457_vanishes, System3.x513_vanishes,
  System3.x89_vanishes, System3.x533_vanishes, System3.x107_vanishes, System3.x56_vanishes,
  System3.x55_vanishes, System3.x53_vanishes, System3.x220_vanishes, System3.x222_vanishes,
  System3.x231_vanishes, System3.x232_vanishes, System3.x320_vanishes, System3.x52_vanishes,
  System3.x225_vanishes, System3.x257_vanishes, System3.x322_vanishes, System3.x486_vanishes,
  System3.x470_vanishes, System3.x196_vanishes, System3.x556_vanishes, System3.x488_vanishes,
  System3.x478_vanishes, System3.x450_vanishes, System3.x469_vanishes, System3.x466_vanishes,
  System3.x550_vanishes, System3.x324_vanishes, System3.x249_vanishes, System3.x465_vanishes,
  System3.x263_vanishes, System3.x568_vanishes, System3.x564_vanishes, System3.x557_vanishes,
  System3.x555_vanishes, System3.x325_vanishes, System3.x259_vanishes, System3.x158_vanishes,
  System3.x479_vanishes, System3.x481_vanishes, System3.x468_vanishes, System3.x125_vanishes,
  System3.x177_vanishes, System3.x88_vanishes, System3.x120_vanishes, System3.x119_vanishes,
  System3.x504_vanishes, System3.x562_vanishes, System3.x563_vanishes, System3.x559_vanishes,
  System3.x558_vanishes, System3.x566_vanishes, System3.x219_vanishes, System3.x547_vanishes,
  System3.x199_vanishes, System3.x451_vanishes, System3.x477_vanishes, System3.x458_vanishes,
  System3.x508_vanishes, System3.x129_vanishes, System3.x245_vanishes, System3.x67_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match14_1`
number_text match14_1_bits "
400580002004030000100004000000c6002000240100018090400a001200648001000000020800012000640000000002
00000002200000000040050200000004000001000000400000008000060000000c000000100a00000010000001000001
000000060100010000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
00000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match14_1 : List (ℕ × Form) :=
  [(984, System3.tab.x522.full System3.K N System3.tab), (1000, System3.tab.x467.full System3.K N
  System3.tab), (1009, System3.tab.x496.full System3.K N System3.tab), (1010,
  System3.tab.x516.full System3.K N System3.tab), (1040, System3.tab.x233.full System3.K N
  System3.tab), (1064, System3.tab.x217.full System3.K N System3.tab), (1092,
  System3.tab.x264.full System3.K N System3.tab), (1121, System3.tab.x517.full System3.K N
  System3.tab), (1123, System3.tab.x287.full System3.K N System3.tab), (1132,
  System3.tab.x552.full System3.K N System3.tab), (1162, System3.tab.x561.full System3.K N
  System3.tab), (1163, System3.tab.x505.full System3.K N System3.tab), (1193,
  System3.tab.x453.full System3.K N System3.tab), (1194, System3.tab.x480.full System3.K N
  System3.tab), (1215, System3.tab.x551.full System3.K N System3.tab), (1246,
  System3.tab.x248.full System3.K N System3.tab), (1272, System3.tab.x323.full System3.K N
  System3.tab), (1298, System3.tab.x503.full System3.K N System3.tab), (1329,
  System3.tab.x286.full System3.K N System3.tab), (1336, System3.tab.x206.full System3.K N
  System3.tab), (1338, System3.tab.x66.full System3.K N System3.tab), (1350, System3.tab.x216.full
  System3.K N System3.tab), (1389, System3.tab.x234.full System3.K N System3.tab), (1393,
  System3.tab.x560.full System3.K N System3.tab), (1425, System3.tab.x243.full System3.K N
  System3.tab), (1466, System3.tab.x180.full System3.K N System3.tab), (1469,
  System3.tab.x114.full System3.K N System3.tab), (1470, System3.tab.x223.full System3.K N
  System3.tab), (1485, System3.tab.x565.full System3.K N System3.tab), (1488,
  System3.tab.x509.full System3.K N System3.tab), (1507, System3.tab.x554.full System3.K N
  System3.tab), (1513, System3.tab.x253.full System3.K N System3.tab), (1544,
  System3.tab.x251.full System3.K N System3.tab), (1559, System3.tab.x97.full System3.K N
  System3.tab), (1562, System3.tab.x514.full System3.K N System3.tab), (1565,
  System3.tab.x208.full System3.K N System3.tab), (1566, System3.tab.x319.full System3.K N
  System3.tab), (1577, System3.tab.x493.full System3.K N System3.tab), (1580,
  System3.tab.x207.full System3.K N System3.tab), (1593, System3.tab.x244.full System3.K N
  System3.tab), (1595, System3.tab.x93.full System3.K N System3.tab), (1606, System3.tab.x178.full
  System3.K N System3.tab), (1612, System3.tab.x520.full System3.K N System3.tab), (1615,
  System3.tab.x510.full System3.K N System3.tab), (1623, System3.tab.x218.full System3.K N
  System3.tab), (1624, System3.tab.x275.full System3.K N System3.tab), (1640,
  System3.tab.x482.full System3.K N System3.tab), (1650, System3.tab.x291.full System3.K N
  System3.tab), (1653, System3.tab.x288.full System3.K N System3.tab), (1669,
  System3.tab.x548.full System3.K N System3.tab), (1681, System3.tab.x462.full System3.K N
  System3.tab), (1682, System3.tab.x487.full System3.K N System3.tab), (1686,
  System3.tab.x501.full System3.K N System3.tab), (1687, System3.tab.x461.full System3.K N
  System3.tab), (1714, System3.tab.x128.full System3.K N System3.tab), (1732,
  System3.tab.x212.full System3.K N System3.tab), (1752, System3.tab.x204.full System3.K N
  System3.tab), (1753, System3.tab.x200.full System3.K N System3.tab), (1762,
  System3.tab.x549.full System3.K N System3.tab), (1773, System3.tab.x544.full System3.K N
  System3.tab), (1791, System3.tab.x460.full System3.K N System3.tab), (1792, System3.tab.x62.full
  System3.K N System3.tab), (1794, System3.tab.x247.full System3.K N System3.tab), (1806,
  System3.tab.x242.full System3.K N System3.tab)]

theorem match14_1_ok : (Nat.beq (bitsOf match14_1) match14_1_bits &&
    matchPortion System3.K N K M (digit16 map3) (renum K solPerm)
      (sol.f) match14_1) = true := by
  decide +kernel

theorem match14_1_vanish : RowsVanish bad System3.value match14_1 :=
  ⟨System3.x522_vanishes, System3.x467_vanishes, System3.x496_vanishes, System3.x516_vanishes,
  System3.x233_vanishes, System3.x217_vanishes, System3.x264_vanishes, System3.x517_vanishes,
  System3.x287_vanishes, System3.x552_vanishes, System3.x561_vanishes, System3.x505_vanishes,
  System3.x453_vanishes, System3.x480_vanishes, System3.x551_vanishes, System3.x248_vanishes,
  System3.x323_vanishes, System3.x503_vanishes, System3.x286_vanishes, System3.x206_vanishes,
  System3.x66_vanishes, System3.x216_vanishes, System3.x234_vanishes, System3.x560_vanishes,
  System3.x243_vanishes, System3.x180_vanishes, System3.x114_vanishes, System3.x223_vanishes,
  System3.x565_vanishes, System3.x509_vanishes, System3.x554_vanishes, System3.x253_vanishes,
  System3.x251_vanishes, System3.x97_vanishes, System3.x514_vanishes, System3.x208_vanishes,
  System3.x319_vanishes, System3.x493_vanishes, System3.x207_vanishes, System3.x244_vanishes,
  System3.x93_vanishes, System3.x178_vanishes, System3.x520_vanishes, System3.x510_vanishes,
  System3.x218_vanishes, System3.x275_vanishes, System3.x482_vanishes, System3.x291_vanishes,
  System3.x288_vanishes, System3.x548_vanishes, System3.x462_vanishes, System3.x487_vanishes,
  System3.x501_vanishes, System3.x461_vanishes, System3.x128_vanishes, System3.x212_vanishes,
  System3.x204_vanishes, System3.x200_vanishes, System3.x549_vanishes, System3.x544_vanishes,
  System3.x460_vanishes, System3.x62_vanishes, System3.x247_vanishes, System3.x242_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match14_2`
number_text match14_2_bits "
190800004100040080100200041601200000000000000410410000500000020200000000001020220009040000000000
08810090800000000040480041000100001010000c00001000240000006004008000000058000c020403001000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
00000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match14_2 : List (ℕ × Form) :=
  [(1844, System3.tab.x464.full System3.K N System3.tab), (1856, System3.tab.x103.full System3.K N
  System3.tab), (1857, System3.tab.x255.full System3.K N System3.tab), (1866,
  System3.tab.x494.full System3.K N System3.tab), (1873, System3.tab.x539.full System3.K N
  System3.tab), (1882, System3.tab.x236.full System3.K N System3.tab), (1883,
  System3.tab.x235.full System3.K N System3.tab), (1899, System3.tab.x91.full System3.K N
  System3.tab), (1900, System3.tab.x115.full System3.K N System3.tab), (1902, System3.tab.x70.full
  System3.K N System3.tab), (1935, System3.tab.x545.full System3.K N System3.tab), (1946,
  System3.tab.x515.full System3.K N System3.tab), (1957, System3.tab.x483.full System3.K N
  System3.tab), (1958, System3.tab.x170.full System3.K N System3.tab), (1986,
  System3.tab.x254.full System3.K N System3.tab), (1989, System3.tab.x484.full System3.K N
  System3.tab), (2004, System3.tab.x239.full System3.K N System3.tab), (2026, System3.tab.x98.full
  System3.K N System3.tab), (2027, System3.tab.x99.full System3.K N System3.tab), (2044,
  System3.tab.x184.full System3.K N System3.tab), (2052, System3.tab.x546.full System3.K N
  System3.tab), (2072, System3.tab.x105.full System3.K N System3.tab), (2088,
  System3.tab.x252.full System3.K N System3.tab), (2094, System3.tab.x492.full System3.K N
  System3.tab), (2107, System3.tab.x189.full System3.K N System3.tab), (2110,
  System3.tab.x188.full System3.K N System3.tab), (2118, System3.tab.x145.full System3.K N
  System3.tab), (2159, System3.tab.x500.full System3.K N System3.tab), (2164,
  System3.tab.x237.full System3.K N System3.tab), (2167, System3.tab.x537.full System3.K N
  System3.tab), (2176, System3.tab.x250.full System3.K N System3.tab), (2183,
  System3.tab.x490.full System3.K N System3.tab), (2187, System3.tab.x227.full System3.K N
  System3.tab), (2234, System3.tab.x553.full System3.K N System3.tab), (2240,
  System3.tab.x181.full System3.K N System3.tab), (2243, System3.tab.x498.full System3.K N
  System3.tab), (2257, System3.tab.x224.full System3.K N System3.tab), (2261,
  System3.tab.x108.full System3.K N System3.tab), (2269, System3.tab.x518.full System3.K N
  System3.tab), (2276, System3.tab.x151.full System3.K N System3.tab), (2321,
  System3.tab.x135.full System3.K N System3.tab), (2329, System3.tab.x132.full System3.K N
  System3.tab), (2356, System3.tab.x511.full System3.K N System3.tab), (2358,
  System3.tab.x512.full System3.K N System3.tab), (2376, System3.tab.x523.full System3.K N
  System3.tab), (2382, System3.tab.x476.full System3.K N System3.tab), (2388,
  System3.tab.x203.full System3.K N System3.tab), (2394, System3.tab.x210.full System3.K N
  System3.tab), (2453, System3.tab.x209.full System3.K N System3.tab), (2456,
  System3.tab.x176.full System3.K N System3.tab), (2465, System3.tab.x182.full System3.K N
  System3.tab), (2466, System3.tab.x94.full System3.K N System3.tab), (2468, System3.tab.x95.full
  System3.K N System3.tab), (2474, System3.tab.x463.full System3.K N System3.tab), (2489,
  System3.tab.x143.full System3.K N System3.tab), (2500, System3.tab.x134.full System3.K N
  System3.tab), (2511, System3.tab.x475.full System3.K N System3.tab), (2522,
  System3.tab.x531.full System3.K N System3.tab), (2536, System3.tab.x201.full System3.K N
  System3.tab), (2542, System3.tab.x92.full System3.K N System3.tab), (2563, System3.tab.x130.full
  System3.K N System3.tab), (2568, System3.tab.x289.full System3.K N System3.tab), (2571,
  System3.tab.x471.full System3.K N System3.tab), (2572, System3.tab.x68.full System3.K N
  System3.tab)]

theorem match14_2_ok : (Nat.beq (bitsOf match14_2) match14_2_bits &&
    matchPortion System3.K N K M (digit16 map3) (renum K solPerm)
      (sol.f) match14_2) = true := by
  decide +kernel

theorem match14_2_vanish : RowsVanish bad System3.value match14_2 :=
  ⟨System3.x464_vanishes, System3.x103_vanishes, System3.x255_vanishes, System3.x494_vanishes,
  System3.x539_vanishes, System3.x236_vanishes, System3.x235_vanishes, System3.x91_vanishes,
  System3.x115_vanishes, System3.x70_vanishes, System3.x545_vanishes, System3.x515_vanishes,
  System3.x483_vanishes, System3.x170_vanishes, System3.x254_vanishes, System3.x484_vanishes,
  System3.x239_vanishes, System3.x98_vanishes, System3.x99_vanishes, System3.x184_vanishes,
  System3.x546_vanishes, System3.x105_vanishes, System3.x252_vanishes, System3.x492_vanishes,
  System3.x189_vanishes, System3.x188_vanishes, System3.x145_vanishes, System3.x500_vanishes,
  System3.x237_vanishes, System3.x537_vanishes, System3.x250_vanishes, System3.x490_vanishes,
  System3.x227_vanishes, System3.x553_vanishes, System3.x181_vanishes, System3.x498_vanishes,
  System3.x224_vanishes, System3.x108_vanishes, System3.x518_vanishes, System3.x151_vanishes,
  System3.x135_vanishes, System3.x132_vanishes, System3.x511_vanishes, System3.x512_vanishes,
  System3.x523_vanishes, System3.x476_vanishes, System3.x203_vanishes, System3.x210_vanishes,
  System3.x209_vanishes, System3.x176_vanishes, System3.x182_vanishes, System3.x94_vanishes,
  System3.x95_vanishes, System3.x463_vanishes, System3.x143_vanishes, System3.x134_vanishes,
  System3.x475_vanishes, System3.x531_vanishes, System3.x201_vanishes, System3.x92_vanishes,
  System3.x130_vanishes, System3.x289_vanishes, System3.x471_vanishes, System3.x68_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match14_3`
number_text match14_3_bits "
400000000000000000000004000000000000004020040000000000000000000000000000000000022820004200101000
0100002043000804408000000414020010000600b0081041012000808000002000000000100200800201010064080801
000000000048820000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match14_3 : List (ℕ × Form) :=
  [(2573, System3.tab.x131.full System3.K N System3.tab), (2579, System3.tab.x144.full System3.K N
  System3.tab), (2583, System3.tab.x506.full System3.K N System3.tab), (2586, System3.tab.x65.full
  System3.K N System3.tab), (2628, System3.tab.x54.full System3.K N System3.tab), (2639,
  System3.tab.x90.full System3.K N System3.tab), (2647, System3.tab.x127.full System3.K N
  System3.tab), (2654, System3.tab.x298.full System3.K N System3.tab), (2657,
  System3.tab.x472.full System3.K N System3.tab), (2658, System3.tab.x497.full System3.K N
  System3.tab), (2668, System3.tab.x230.full System3.K N System3.tab), (2676,
  System3.tab.x221.full System3.K N System3.tab), (2685, System3.tab.x473.full System3.K N
  System3.tab), (2699, System3.tab.x536.full System3.K N System3.tab), (2709,
  System3.tab.x226.full System3.K N System3.tab), (2720, System3.tab.x567.full System3.K N
  System3.tab), (2761, System3.tab.x530.full System3.K N System3.tab), (2787,
  System3.tab.x491.full System3.K N System3.tab), (2795, System3.tab.x521.full System3.K N
  System3.tab), (2809, System3.tab.x51.full System3.K N System3.tab), (2812, System3.tab.x122.full
  System3.K N System3.tab), (2820, System3.tab.x77.full System3.K N System3.tab), (2826,
  System3.tab.x542.full System3.K N System3.tab), (2832, System3.tab.x499.full System3.K N
  System3.tab), (2839, System3.tab.x123.full System3.K N System3.tab), (2848, System3.tab.x84.full
  System3.K N System3.tab), (2849, System3.tab.x535.full System3.K N System3.tab), (2851,
  System3.tab.x80.full System3.K N System3.tab), (2861, System3.tab.x202.full System3.K N
  System3.tab), (2862, System3.tab.x168.full System3.K N System3.tab), (2880,
  System3.tab.x215.full System3.K N System3.tab), (2893, System3.tab.x72.full System3.K N
  System3.tab), (2902, System3.tab.x154.full System3.K N System3.tab), (2904,
  System3.tab.x106.full System3.K N System3.tab), (2910, System3.tab.x102.full System3.K N
  System3.tab), (2939, System3.tab.x519.full System3.K N System3.tab), (2946,
  System3.tab.x228.full System3.K N System3.tab), (2950, System3.tab.x543.full System3.K N
  System3.tab), (2959, System3.tab.x538.full System3.K N System3.tab), (2972,
  System3.tab.x314.full System3.K N System3.tab), (2973, System3.tab.x58.full System3.K N
  System3.tab), (2978, System3.tab.x96.full System3.K N System3.tab), (2985, System3.tab.x87.full
  System3.K N System3.tab), (3004, System3.tab.x527.full System3.K N System3.tab), (3024,
  System3.tab.x526.full System3.K N System3.tab), (3032, System3.tab.x502.full System3.K N
  System3.tab), (3045, System3.tab.x83.full System3.K N System3.tab), (3050, System3.tab.x104.full
  System3.K N System3.tab), (3065, System3.tab.x85.full System3.K N System3.tab), (3071,
  System3.tab.x529.full System3.K N System3.tab), (3073, System3.tab.x142.full System3.K N
  System3.tab), (3077, System3.tab.x532.full System3.K N System3.tab), (3222,
  System3.tab.x474.full System3.K N System3.tab), (3233, System3.tab.x76.full System3.K N
  System3.tab), (3242, System3.tab.x86.full System3.K N System3.tab), (3302, System3.tab.x507.full
  System3.K N System3.tab), (3394, System3.tab.x454.full System3.K N System3.tab)]

theorem match14_3_ok : (Nat.beq (bitsOf match14_3) match14_3_bits &&
    matchPortion System3.K N K M (digit16 map3) (renum K solPerm)
      (sol.f) match14_3) = true := by
  decide +kernel

theorem match14_3_vanish : RowsVanish bad System3.value match14_3 :=
  ⟨System3.x131_vanishes, System3.x144_vanishes, System3.x506_vanishes, System3.x65_vanishes,
  System3.x54_vanishes, System3.x90_vanishes, System3.x127_vanishes, System3.x298_vanishes,
  System3.x472_vanishes, System3.x497_vanishes, System3.x230_vanishes, System3.x221_vanishes,
  System3.x473_vanishes, System3.x536_vanishes, System3.x226_vanishes, System3.x567_vanishes,
  System3.x530_vanishes, System3.x491_vanishes, System3.x521_vanishes, System3.x51_vanishes,
  System3.x122_vanishes, System3.x77_vanishes, System3.x542_vanishes, System3.x499_vanishes,
  System3.x123_vanishes, System3.x84_vanishes, System3.x535_vanishes, System3.x80_vanishes,
  System3.x202_vanishes, System3.x168_vanishes, System3.x215_vanishes, System3.x72_vanishes,
  System3.x154_vanishes, System3.x106_vanishes, System3.x102_vanishes, System3.x519_vanishes,
  System3.x228_vanishes, System3.x543_vanishes, System3.x538_vanishes, System3.x314_vanishes,
  System3.x58_vanishes, System3.x96_vanishes, System3.x87_vanishes, System3.x527_vanishes,
  System3.x526_vanishes, System3.x502_vanishes, System3.x83_vanishes, System3.x104_vanishes,
  System3.x85_vanishes, System3.x529_vanishes, System3.x142_vanishes, System3.x532_vanishes,
  System3.x474_vanishes, System3.x76_vanishes, System3.x86_vanishes, System3.x507_vanishes,
  System3.x454_vanishes, trivial⟩

theorem match14 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor (Nat.lor match14_0_bits match14_1_bits) (Nat.lor match14_2_bits match14_3_bits)) :=
  (((Bits.of_portion portion3 _ match14_0_ok (match14_0_vanish))).or
    ((Bits.of_portion portion3 _ match14_1_ok (match14_1_vanish)))).or
    (((Bits.of_portion portion3 _ match14_2_ok (match14_2_vanish))).or
    ((Bits.of_portion portion3 _ match14_3_ok (match14_3_vanish))))

end QED.FourLoop.LoopC.NumC.Solution
