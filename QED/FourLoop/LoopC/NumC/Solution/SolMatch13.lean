/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System3.Vanish1
public import QED.FourLoop.LoopC.NumC.Solution.SolData
public import QED.FourLoop.LoopB.RenumberText
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion3
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored relations and the certificates, part 13

The stored forms are those of the certificates of the file
`QED.FourLoop.LoopC.NumC.System3.Vanish1` in the new order of the columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match13_0`
number_text match13_0_bits "
20000081020080800000000400800008881002c18210084000300001002408042002400084800cc4180006108e080010
00000000200000400000000000000000000802803800c10004220"

/-- Certificates with the numbers of their relations. -/
noncomputable def match13_0 : List (ℕ × Form) :=
  [(5, System3.tab.r4282.full System3.K N System3.tab), (9, System3.tab.x12.full System3.K N
  System3.tab), (14, System3.tab.x13.full System3.K N System3.tab), (28, System3.tab.r4335.full
  System3.K N System3.tab), (34, System3.tab.r4274.full System3.K N System3.tab), (35,
  System3.tab.r4275.full System3.K N System3.tab), (47, System3.tab.r3236.full System3.K N
  System3.tab), (48, System3.tab.r3235.full System3.K N System3.tab), (49, System3.tab.r3237.full
  System3.K N System3.tab), (59, System3.tab.r3084.full System3.K N System3.tab), (61,
  System3.tab.r3086.full System3.K N System3.tab), (71, System3.tab.r2655.full System3.K N
  System3.tab), (154, System3.tab.r2497.full System3.K N System3.tab), (177,
  System3.tab.r4344.full System3.K N System3.tab), (216, System3.tab.r4437.full System3.K N
  System3.tab), (231, System3.tab.r3631.full System3.K N System3.tab), (237,
  System3.tab.r4040.full System3.K N System3.tab), (238, System3.tab.r4037.full System3.K N
  System3.tab), (239, System3.tab.r4039.full System3.K N System3.tab), (243,
  System3.tab.r3319.full System3.K N System3.tab), (248, System3.tab.r3834.full System3.K N
  System3.tab), (253, System3.tab.r3591.full System3.K N System3.tab), (254,
  System3.tab.r3382.full System3.K N System3.tab), (271, System3.tab.r2629.full System3.K N
  System3.tab), (272, System3.tab.r2622.full System3.K N System3.tab), (278,
  System3.tab.r4034.full System3.K N System3.tab), (282, System3.tab.r4283.full System3.K N
  System3.tab), (283, System3.tab.r4328.full System3.K N System3.tab), (286,
  System3.tab.r4281.full System3.K N System3.tab), (287, System3.tab.r4306.full System3.K N
  System3.tab), (299, System3.tab.r2558.full System3.K N System3.tab), (302,
  System3.tab.r3262.full System3.K N System3.tab), (307, System3.tab.r3408.full System3.K N
  System3.tab), (322, System3.tab.r2522.full System3.K N System3.tab), (325,
  System3.tab.r4297.full System3.K N System3.tab), (337, System3.tab.r4416.full System3.K N
  System3.tab), (342, System3.tab.r4321.full System3.K N System3.tab), (351,
  System3.tab.r2302.full System3.K N System3.tab), (358, System3.tab.r4411.full System3.K N
  System3.tab), (361, System3.tab.r2517.full System3.K N System3.tab), (372,
  System3.tab.r3325.full System3.K N System3.tab), (392, System3.tab.r3670.full System3.K N
  System3.tab), (393, System3.tab.r2415.full System3.K N System3.tab), (410,
  System3.tab.r4101.full System3.K N System3.tab), (415, System3.tab.r2961.full System3.K N
  System3.tab), (424, System3.tab.r3625.full System3.K N System3.tab), (429,
  System3.tab.r2908.full System3.K N System3.tab), (435, System3.tab.r2461.full System3.K N
  System3.tab), (436, System3.tab.r2460.full System3.K N System3.tab), (442,
  System3.tab.r2760.full System3.K N System3.tab), (443, System3.tab.r3991.full System3.K N
  System3.tab), (445, System3.tab.r3604.full System3.K N System3.tab), (456,
  System3.tab.r4382.full System3.K N System3.tab), (463, System3.tab.r2776.full System3.K N
  System3.tab), (467, System3.tab.r2591.full System3.K N System3.tab), (471,
  System3.tab.r3759.full System3.K N System3.tab), (491, System3.tab.r4434.full System3.K N
  System3.tab), (502, System3.tab.r4365.full System3.K N System3.tab), (539,
  System3.tab.r3606.full System3.K N System3.tab), (547, System3.tab.r3458.full System3.K N
  System3.tab), (557, System3.tab.r3819.full System3.K N System3.tab), (564,
  System3.tab.r2877.full System3.K N System3.tab), (571, System3.tab.r3218.full System3.K N
  System3.tab), (593, System3.tab.r3093.full System3.K N System3.tab)]

theorem match13_0_ok : (Nat.beq (bitsOf match13_0) match13_0_bits &&
    matchPortion System3.K N K M (digit16 map3) (renum K solPerm)
      (sol.f) match13_0) = true := by
  decide +kernel

theorem match13_0_vanish : RowsVanish bad System3.value match13_0 :=
  ⟨System3.r4282_vanishes, System3.x12_vanishes, System3.x13_vanishes, System3.r4335_vanishes,
  System3.r4274_vanishes, System3.r4275_vanishes, System3.r3236_vanishes, System3.r3235_vanishes,
  System3.r3237_vanishes, System3.r3084_vanishes, System3.r3086_vanishes, System3.r2655_vanishes,
  System3.r2497_vanishes, System3.r4344_vanishes, System3.r4437_vanishes, System3.r3631_vanishes,
  System3.r4040_vanishes, System3.r4037_vanishes, System3.r4039_vanishes, System3.r3319_vanishes,
  System3.r3834_vanishes, System3.r3591_vanishes, System3.r3382_vanishes, System3.r2629_vanishes,
  System3.r2622_vanishes, System3.r4034_vanishes, System3.r4283_vanishes, System3.r4328_vanishes,
  System3.r4281_vanishes, System3.r4306_vanishes, System3.r2558_vanishes, System3.r3262_vanishes,
  System3.r3408_vanishes, System3.r2522_vanishes, System3.r4297_vanishes, System3.r4416_vanishes,
  System3.r4321_vanishes, System3.r2302_vanishes, System3.r4411_vanishes, System3.r2517_vanishes,
  System3.r3325_vanishes, System3.r3670_vanishes, System3.r2415_vanishes, System3.r4101_vanishes,
  System3.r2961_vanishes, System3.r3625_vanishes, System3.r2908_vanishes, System3.r2461_vanishes,
  System3.r2460_vanishes, System3.r2760_vanishes, System3.r3991_vanishes, System3.r3604_vanishes,
  System3.r4382_vanishes, System3.r2776_vanishes, System3.r2591_vanishes, System3.r3759_vanishes,
  System3.r4434_vanishes, System3.r4365_vanishes, System3.r3606_vanishes, System3.r3458_vanishes,
  System3.r3819_vanishes, System3.r2877_vanishes, System3.r3218_vanishes, System3.r3093_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match13_1`
number_text match13_1_bits "
220000000000000c008907000802800000c0801860004000000088004280000000000000000001000014800104014000
0010928008200000000020040021000010000000008841c302c448400400000006000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match13_1 : List (ℕ × Form) :=
  [(625, System3.tab.r2438.full System3.K N System3.tab), (626, System3.tab.r3701.full System3.K N
  System3.tab), (658, System3.tab.r2482.full System3.K N System3.tab), (670,
  System3.tab.r3937.full System3.K N System3.tab), (675, System3.tab.r4420.full System3.K N
  System3.tab), (678, System3.tab.r4426.full System3.K N System3.tab), (682,
  System3.tab.r4421.full System3.K N System3.tab), (686, System3.tab.r4322.full System3.K N
  System3.tab), (687, System3.tab.r4325.full System3.K N System3.tab), (689,
  System3.tab.r4329.full System3.K N System3.tab), (696, System3.tab.r4299.full System3.K N
  System3.tab), (697, System3.tab.r4293.full System3.K N System3.tab), (702,
  System3.tab.r3918.full System3.K N System3.tab), (703, System3.tab.r3916.full System3.K N
  System3.tab), (704, System3.tab.r3913.full System3.K N System3.tab), (710,
  System3.tab.r3941.full System3.K N System3.tab), (715, System3.tab.r2564.full System3.K N
  System3.tab), (719, System3.tab.r2199.full System3.K N System3.tab), (756,
  System3.tab.r3794.full System3.K N System3.tab), (776, System3.tab.r2938.full System3.K N
  System3.tab), (781, System3.tab.r4419.full System3.K N System3.tab), (794,
  System3.tab.r4044.full System3.K N System3.tab), (805, System3.tab.r3814.full System3.K N
  System3.tab), (845, System3.tab.r4093.full System3.K N System3.tab), (851,
  System3.tab.r3090.full System3.K N System3.tab), (863, System3.tab.r3675.full System3.K N
  System3.tab), (865, System3.tab.r3738.full System3.K N System3.tab), (868,
  System3.tab.r2431.full System3.K N System3.tab), (871, System3.tab.r2328.full System3.K N
  System3.tab), (876, System3.tab.r3276.full System3.K N System3.tab), (902,
  System3.tab.r3056.full System3.K N System3.tab), (904, System3.tab.r3083.full System3.K N
  System3.tab), (914, System3.tab.r2401.full System3.K N System3.tab), (920,
  System3.tab.r4031.full System3.K N System3.tab), (935, System3.tab.r4324.full System3.K N
  System3.tab), (938, System3.tab.r4313.full System3.K N System3.tab), (940,
  System3.tab.r4314.full System3.K N System3.tab), (960, System3.tab.r3261.full System3.K N
  System3.tab), (1039, System3.tab.r2596.full System3.K N System3.tab), (1041,
  System3.tab.r2159.full System3.K N System3.tab), (1046, System3.tab.r2946.full System3.K N
  System3.tab), (1059, System3.tab.r3109.full System3.K N System3.tab), (1063,
  System3.tab.r3813.full System3.K N System3.tab), (1094, System3.tab.r2989.full System3.K N
  System3.tab), (1109, System3.tab.r3088.full System3.K N System3.tab), (1110,
  System3.tab.r3816.full System3.K N System3.tab), (1115, System3.tab.r2440.full System3.K N
  System3.tab), (1116, System3.tab.r2448.full System3.K N System3.tab), (1127,
  System3.tab.r2310.full System3.K N System3.tab), (1134, System3.tab.r2316.full System3.K N
  System3.tab), (1135, System3.tab.r2423.full System3.K N System3.tab), (1159,
  System3.tab.r4392.full System3.K N System3.tab), (1161, System3.tab.r4354.full System3.K N
  System3.tab), (1171, System3.tab.r2395.full System3.K N System3.tab), (1184,
  System3.tab.r4372.full System3.K N System3.tab), (1185, System3.tab.r4422.full System3.K N
  System3.tab), (1186, System3.tab.r4403.full System3.K N System3.tab), (1192,
  System3.tab.r4351.full System3.K N System3.tab), (1195, System3.tab.r4305.full System3.K N
  System3.tab), (1199, System3.tab.r4292.full System3.K N System3.tab), (1210,
  System3.tab.r3245.full System3.K N System3.tab), (1211, System3.tab.r3928.full System3.K N
  System3.tab), (1265, System3.tab.r2158.full System3.K N System3.tab), (1269,
  System3.tab.r2551.full System3.K N System3.tab)]

theorem match13_1_ok : (Nat.beq (bitsOf match13_1) match13_1_bits &&
    matchPortion System3.K N K M (digit16 map3) (renum K solPerm)
      (sol.f) match13_1) = true := by
  decide +kernel

theorem match13_1_vanish : RowsVanish bad System3.value match13_1 :=
  ⟨System3.r2438_vanishes, System3.r3701_vanishes, System3.r2482_vanishes, System3.r3937_vanishes,
  System3.r4420_vanishes, System3.r4426_vanishes, System3.r4421_vanishes, System3.r4322_vanishes,
  System3.r4325_vanishes, System3.r4329_vanishes, System3.r4299_vanishes, System3.r4293_vanishes,
  System3.r3918_vanishes, System3.r3916_vanishes, System3.r3913_vanishes, System3.r3941_vanishes,
  System3.r2564_vanishes, System3.r2199_vanishes, System3.r3794_vanishes, System3.r2938_vanishes,
  System3.r4419_vanishes, System3.r4044_vanishes, System3.r3814_vanishes, System3.r4093_vanishes,
  System3.r3090_vanishes, System3.r3675_vanishes, System3.r3738_vanishes, System3.r2431_vanishes,
  System3.r2328_vanishes, System3.r3276_vanishes, System3.r3056_vanishes, System3.r3083_vanishes,
  System3.r2401_vanishes, System3.r4031_vanishes, System3.r4324_vanishes, System3.r4313_vanishes,
  System3.r4314_vanishes, System3.r3261_vanishes, System3.r2596_vanishes, System3.r2159_vanishes,
  System3.r2946_vanishes, System3.r3109_vanishes, System3.r3813_vanishes, System3.r2989_vanishes,
  System3.r3088_vanishes, System3.r3816_vanishes, System3.r2440_vanishes, System3.r2448_vanishes,
  System3.r2310_vanishes, System3.r2316_vanishes, System3.r2423_vanishes, System3.r4392_vanishes,
  System3.r4354_vanishes, System3.r2395_vanishes, System3.r4372_vanishes, System3.r4422_vanishes,
  System3.r4403_vanishes, System3.r4351_vanishes, System3.r4305_vanishes, System3.r4292_vanishes,
  System3.r3245_vanishes, System3.r3928_vanishes, System3.r2158_vanishes, System3.r2551_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match13_2`
number_text match13_2_bits "
5000000000800100000400000d8004000088004010000000000000000800800200000004000608010000000000000444
00020000010002000800004080000031340206008009c00000001200000040004015000200a009000340080000180400
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
0000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match13_2 : List (ℕ × Form) :=
  [(1286, System3.tab.r3171.full System3.K N System3.tab), (1295, System3.tab.r4366.full System3.K
  N System3.tab), (1296, System3.tab.r4384.full System3.K N System3.tab), (1319,
  System3.tab.r3176.full System3.K N System3.tab), (1330, System3.tab.r3078.full System3.K N
  System3.tab), (1332, System3.tab.r3163.full System3.K N System3.tab), (1333,
  System3.tab.r2964.full System3.K N System3.tab), (1348, System3.tab.r3052.full System3.K N
  System3.tab), (1351, System3.tab.r3008.full System3.K N System3.tab), (1361,
  System3.tab.r4045.full System3.K N System3.tab), (1363, System3.tab.r3924.full System3.K N
  System3.tab), (1373, System3.tab.r3183.full System3.K N System3.tab), (1388,
  System3.tab.r3546.full System3.K N System3.tab), (1390, System3.tab.r3138.full System3.K N
  System3.tab), (1392, System3.tab.r3542.full System3.K N System3.tab), (1402,
  System3.tab.r2303.full System3.K N System3.tab), (1418, System3.tab.r3977.full System3.K N
  System3.tab), (1445, System3.tab.r4068.full System3.K N System3.tab), (1448,
  System3.tab.r4067.full System3.K N System3.tab), (1482, System3.tab.r4380.full System3.K N
  System3.tab), (1483, System3.tab.r2285.full System3.K N System3.tab), (1484,
  System3.tab.r4386.full System3.K N System3.tab), (1487, System3.tab.r4355.full System3.K N
  System3.tab), (1499, System3.tab.r2160.full System3.K N System3.tab), (1509,
  System3.tab.r2966.full System3.K N System3.tab), (1510, System3.tab.r3244.full System3.K N
  System3.tab), (1517, System3.tab.r3940.full System3.K N System3.tab), (1526,
  System3.tab.r4371.full System3.K N System3.tab), (1528, System3.tab.r4418.full System3.K N
  System3.tab), (1529, System3.tab.r4066.full System3.K N System3.tab), (1532,
  System3.tab.r2542.full System3.K N System3.tab), (1536, System3.tab.r4340.full System3.K N
  System3.tab), (1537, System3.tab.r4343.full System3.K N System3.tab), (1563,
  System3.tab.r3409.full System3.K N System3.tab), (1570, System3.tab.r3264.full System3.K N
  System3.tab), (1591, System3.tab.r3144.full System3.K N System3.tab), (1605,
  System3.tab.r2443.full System3.K N System3.tab), (1620, System3.tab.r2336.full System3.K N
  System3.tab), (1645, System3.tab.r2105.full System3.K N System3.tab), (1662,
  System3.tab.r4424.full System3.K N System3.tab), (1666, System3.tab.r4441.full System3.K N
  System3.tab), (1670, System3.tab.r4410.full System3.K N System3.tab), (1724,
  System3.tab.r3139.full System3.K N System3.tab), (1735, System3.tab.r2589.full System3.K N
  System3.tab), (1741, System3.tab.r3240.full System3.K N System3.tab), (1742,
  System3.tab.r3249.full System3.K N System3.tab), (1758, System3.tab.r2485.full System3.K N
  System3.tab), (1789, System3.tab.r2931.full System3.K N System3.tab), (1803,
  System3.tab.r3068.full System3.K N System3.tab), (1815, System3.tab.r2574.full System3.K N
  System3.tab), (1880, System3.tab.r3143.full System3.K N System3.tab), (1890,
  System3.tab.r2560.full System3.K N System3.tab), (1903, System3.tab.r3147.full System3.K N
  System3.tab), (1907, System3.tab.r3148.full System3.K N System3.tab), (1926,
  System3.tab.r3103.full System3.K N System3.tab), (1939, System3.tab.r4402.full System3.K N
  System3.tab), (1940, System3.tab.r4400.full System3.K N System3.tab), (1942,
  System3.tab.r4406.full System3.K N System3.tab), (1943, System3.tab.r4433.full System3.K N
  System3.tab), (1966, System3.tab.r3149.full System3.K N System3.tab), (1988,
  System3.tab.r2563.full System3.K N System3.tab), (2003, System3.tab.r3646.full System3.K N
  System3.tab), (2040, System3.tab.r4397.full System3.K N System3.tab), (2042,
  System3.tab.r3771.full System3.K N System3.tab)]

theorem match13_2_ok : (Nat.beq (bitsOf match13_2) match13_2_bits &&
    matchPortion System3.K N K M (digit16 map3) (renum K solPerm)
      (sol.f) match13_2) = true := by
  decide +kernel

theorem match13_2_vanish : RowsVanish bad System3.value match13_2 :=
  ⟨System3.r3171_vanishes, System3.r4366_vanishes, System3.r4384_vanishes, System3.r3176_vanishes,
  System3.r3078_vanishes, System3.r3163_vanishes, System3.r2964_vanishes, System3.r3052_vanishes,
  System3.r3008_vanishes, System3.r4045_vanishes, System3.r3924_vanishes, System3.r3183_vanishes,
  System3.r3546_vanishes, System3.r3138_vanishes, System3.r3542_vanishes, System3.r2303_vanishes,
  System3.r3977_vanishes, System3.r4068_vanishes, System3.r4067_vanishes, System3.r4380_vanishes,
  System3.r2285_vanishes, System3.r4386_vanishes, System3.r4355_vanishes, System3.r2160_vanishes,
  System3.r2966_vanishes, System3.r3244_vanishes, System3.r3940_vanishes, System3.r4371_vanishes,
  System3.r4418_vanishes, System3.r4066_vanishes, System3.r2542_vanishes, System3.r4340_vanishes,
  System3.r4343_vanishes, System3.r3409_vanishes, System3.r3264_vanishes, System3.r3144_vanishes,
  System3.r2443_vanishes, System3.r2336_vanishes, System3.r2105_vanishes, System3.r4424_vanishes,
  System3.r4441_vanishes, System3.r4410_vanishes, System3.r3139_vanishes, System3.r2589_vanishes,
  System3.r3240_vanishes, System3.r3249_vanishes, System3.r2485_vanishes, System3.r2931_vanishes,
  System3.r3068_vanishes, System3.r2574_vanishes, System3.r3143_vanishes, System3.r2560_vanishes,
  System3.r3147_vanishes, System3.r3148_vanishes, System3.r3103_vanishes, System3.r4402_vanishes,
  System3.r4400_vanishes, System3.r4406_vanishes, System3.r4433_vanishes, System3.r3149_vanishes,
  System3.r2563_vanishes, System3.r3646_vanishes, System3.r4397_vanishes, System3.r3771_vanishes,
  trivial⟩

-- the numbers of the certificates in the list `match13_3`
number_text match13_3_bits "
800000000000000800000000000000000000000000000000000000000000020008000000000040004000000000006000
000000000000800000000000000000000001003000000000000000100000010004000000000000000000008b00084000
000000000000c00000000000200002000100040000000000000011002000040000000420000000000000400411800000
00000018020000000000801000000800400000000000020100a000000000000000200000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match13_3 : List (ℕ × Form) :=
  [(2049, System3.tab.r3115.full System3.K N System3.tab), (2113, System3.tab.r3782.full System3.K
  N System3.tab), (2115, System3.tab.r2578.full System3.K N System3.tab), (2124,
  System3.tab.r3739.full System3.K N System3.tab), (2133, System3.tab.r3935.full System3.K N
  System3.tab), (2186, System3.tab.r3124.full System3.K N System3.tab), (2199,
  System3.tab.r4383.full System3.K N System3.tab), (2224, System3.tab.x39.full System3.K N
  System3.tab), (2235, System3.tab.r2398.full System3.K N System3.tab), (2277,
  System3.tab.r3650.full System3.K N System3.tab), (2287, System3.tab.r2114.full System3.K N
  System3.tab), (2288, System3.tab.r4417.full System3.K N System3.tab), (2339,
  System3.tab.r4401.full System3.K N System3.tab), (2340, System3.tab.r4408.full System3.K N
  System3.tab), (2344, System3.tab.r2531.full System3.K N System3.tab), (2350,
  System3.tab.r2397.full System3.K N System3.tab), (2362, System3.tab.r2212.full System3.K N
  System3.tab), (2417, System3.tab.r2472.full System3.K N System3.tab), (2422,
  System3.tab.r2786.full System3.K N System3.tab), (2454, System3.tab.r2535.full System3.K N
  System3.tab), (2473, System3.tab.r3275.full System3.K N System3.tab), (2484,
  System3.tab.x47.full System3.K N System3.tab), (2488, System3.tab.x25.full System3.K N
  System3.tab), (2550, System3.tab.r2084.full System3.K N System3.tab), (2564,
  System3.tab.r4338.full System3.K N System3.tab), (2581, System3.tab.r3456.full System3.K N
  System3.tab), (2601, System3.tab.x17.full System3.K N System3.tab), (2650, System3.tab.x24.full
  System3.K N System3.tab), (2651, System3.tab.x23.full System3.K N System3.tab), (2714,
  System3.tab.r4429.full System3.K N System3.tab), (2719, System3.tab.r3711.full System3.K N
  System3.tab), (2732, System3.tab.x30.full System3.K N System3.tab), (2733, System3.tab.x40.full
  System3.K N System3.tab), (2735, System3.tab.x42.full System3.K N System3.tab), (2739,
  System3.tab.r2112.full System3.K N System3.tab), (2822, System3.tab.r2976.full System3.K N
  System3.tab), (2836, System3.tab.r2407.full System3.K N System3.tab), (2864,
  System3.tab.r4413.full System3.K N System3.tab), (2928, System3.tab.r4442.full System3.K N
  System3.tab), (2929, System3.tab.r2193.full System3.K N System3.tab), (2940,
  System3.tab.r3773.full System3.K N System3.tab), (3035, System3.tab.x31.full System3.K N
  System3.tab), (3097, System3.tab.r3692.full System3.K N System3.tab), (3098,
  System3.tab.r3683.full System3.K N System3.tab), (3146, System3.tab.r2930.full System3.K N
  System3.tab), (3162, System3.tab.x46.full System3.K N System3.tab), (3207, System3.tab.x15.full
  System3.K N System3.tab), (3221, System3.tab.r2348.full System3.K N System3.tab), (3407,
  System3.tab.r2545.full System3.K N System3.tab), (3467, System3.tab.r2892.full System3.K N
  System3.tab)]

theorem match13_3_ok : (Nat.beq (bitsOf match13_3) match13_3_bits &&
    matchPortion System3.K N K M (digit16 map3) (renum K solPerm)
      (sol.f) match13_3) = true := by
  decide +kernel

theorem match13_3_vanish : RowsVanish bad System3.value match13_3 :=
  ⟨System3.r3115_vanishes, System3.r3782_vanishes, System3.r2578_vanishes, System3.r3739_vanishes,
  System3.r3935_vanishes, System3.r3124_vanishes, System3.r4383_vanishes, System3.x39_vanishes,
  System3.r2398_vanishes, System3.r3650_vanishes, System3.r2114_vanishes, System3.r4417_vanishes,
  System3.r4401_vanishes, System3.r4408_vanishes, System3.r2531_vanishes, System3.r2397_vanishes,
  System3.r2212_vanishes, System3.r2472_vanishes, System3.r2786_vanishes, System3.r2535_vanishes,
  System3.r3275_vanishes, System3.x47_vanishes, System3.x25_vanishes, System3.r2084_vanishes,
  System3.r4338_vanishes, System3.r3456_vanishes, System3.x17_vanishes, System3.x24_vanishes,
  System3.x23_vanishes, System3.r4429_vanishes, System3.r3711_vanishes, System3.x30_vanishes,
  System3.x40_vanishes, System3.x42_vanishes, System3.r2112_vanishes, System3.r2976_vanishes,
  System3.r2407_vanishes, System3.r4413_vanishes, System3.r4442_vanishes, System3.r2193_vanishes,
  System3.r3773_vanishes, System3.x31_vanishes, System3.r3692_vanishes, System3.r3683_vanishes,
  System3.r2930_vanishes, System3.x46_vanishes, System3.x15_vanishes, System3.r2348_vanishes,
  System3.r2545_vanishes, System3.r2892_vanishes, trivial⟩

theorem match13 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor (Nat.lor match13_0_bits match13_1_bits) (Nat.lor match13_2_bits match13_3_bits)) :=
  (((Bits.of_portion portion3 _ match13_0_ok (match13_0_vanish))).or
    ((Bits.of_portion portion3 _ match13_1_ok (match13_1_vanish)))).or
    (((Bits.of_portion portion3 _ match13_2_ok (match13_2_vanish))).or
    ((Bits.of_portion portion3 _ match13_3_ok (match13_3_vanish))))

end QED.FourLoop.LoopC.NumC.Solution
