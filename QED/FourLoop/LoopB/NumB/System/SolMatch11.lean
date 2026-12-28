/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.Vanish11
public import QED.FourLoop.LoopB.NumB.System.SolData
public import QED.FourLoop.LoopB.RenumberText
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored relations and the certificates, part 11

The stored forms are those of the certificates of the file `Vanish11` in the new order of the
columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `match11_0`
number_text match11_0_bits "
401000000002010820000004204008000000081000342000000040200000040680000040480202700084020011401000
000000000000000c0800000000001000000040000400080000040000400000100003000000000000002000a000010000
00110020008000100000000100000000000028000100000004000000200000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match11_0 : List (ℕ × Form) :=
  [(45, tab.x188.full K N tab), (74, tab.x55.full K N tab), (104, tab.x113.full K N tab), (123,
  tab.x119.full K N tab), (125, tab.x120.full K N tab), (176, tab.x82.full K N tab), (212,
  tab.x97.full K N tab), (231, tab.x99.full K N tab), (245, tab.x27.full K N tab), (256,
  tab.x0.full K N tab), (260, tab.x1.full K N tab), (288, tab.x26.full K N tab), (309,
  tab.x202.full K N tab), (311, tab.x10.full K N tab), (325, tab.x3.full K N tab), (384,
  tab.x98.full K N tab), (385, tab.x109.full K N tab), (404, tab.x100.full K N tab), (430,
  tab.x29.full K N tab), (450, tab.x28.full K N tab), (475, tab.x118.full K N tab), (490,
  tab.x22.full K N tab), (510, tab.x46.full K N tab), (540, tab.x186.full K N tab), (587,
  tab.x20.full K N tab), (594, tab.x104.full K N tab), (595, tab.x106.full K N tab), (668,
  tab.x126.full K N tab), (678, tab.x127.full K N tab), (680, tab.x84.full K N tab), (684,
  tab.x59.full K N tab), (697, tab.x45.full K N tab), (706, tab.x128.full K N tab), (711,
  tab.r3858.full K N tab), (724, tab.x125.full K N tab), (725, tab.x108.full K N tab), (726,
  tab.x176.full K N tab), (729, tab.x83.full K N tab), (737, tab.x73.full K N tab), (747,
  tab.x6.full K N tab), (750, tab.x9.full K N tab), (758, tab.x7.full K N tab), (783, tab.x25.full
  K N tab), (785, tab.x110.full K N tab), (786, tab.x12.full K N tab), (794, tab.x23.full K N
  tab), (821, big.r2709.full K N big), (830, tab.x61.full K N tab), (861, tab.x16.full K N tab),
  (866, tab.x18.full K N tab), (868, tab.x143.full K N tab), (869, tab.x21.full K N tab), (884,
  tab.x123.full K N tab), (891, tab.x52.full K N tab), (923, tab.x72.full K N tab), (934,
  tab.x81.full K N tab), (941, tab.x189.full K N tab), (946, tab.x191.full K N tab), (973,
  tab.x5.full K N tab), (979, tab.x121.full K N tab), (984, tab.x40.full K N tab), (993,
  tab.x34.full K N tab), (1028, tab.x19.full K N tab), (1038, tab.x88.full K N tab)]

theorem match11_0_ok : (Nat.beq (bitsOf match11_0) match11_0_bits &&
    matchAll (renum K solPerm) (sol.f) match11_0) = true := by
  decide +kernel

theorem match11_0_vanish : RowsVanish bad value match11_0 :=
  ⟨x188_vanishes, x55_vanishes, x113_vanishes, x119_vanishes, x120_vanishes, x82_vanishes,
  x97_vanishes, x99_vanishes, x27_vanishes, x0_vanishes, x1_vanishes, x26_vanishes, x202_vanishes,
  x10_vanishes, x3_vanishes, x98_vanishes, x109_vanishes, x100_vanishes, x29_vanishes,
  x28_vanishes, x118_vanishes, x22_vanishes, x46_vanishes, x186_vanishes, x20_vanishes,
  x104_vanishes, x106_vanishes, x126_vanishes, x127_vanishes, x84_vanishes, x59_vanishes,
  x45_vanishes, x128_vanishes, r3858_vanishes, x125_vanishes, x108_vanishes, x176_vanishes,
  x83_vanishes, x73_vanishes, x6_vanishes, x9_vanishes, x7_vanishes, x25_vanishes, x110_vanishes,
  x12_vanishes, x23_vanishes, r2709_vanishes, x61_vanishes, x16_vanishes, x18_vanishes,
  x143_vanishes, x21_vanishes, x123_vanishes, x52_vanishes, x72_vanishes, x81_vanishes,
  x189_vanishes, x191_vanishes, x5_vanishes, x121_vanishes, x40_vanishes, x34_vanishes,
  x19_vanishes, x88_vanishes, trivial⟩

-- the numbers of the certificates in the list `match11_1`
number_text match11_1_bits "
a00000004000300000000001000000002180000000204301024000000001040400000004400000001100000000030441
000000000000000000090000008000030080004420020000000100020200000000022000000101004180480000004002
4010400000000101000c0820400800000100000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match11_1 : List (ℕ × Form) :=
  [(1040, tab.x4.full K N tab), (1067, tab.x103.full K N tab), (1078, tab.x2.full K N tab), (1085,
  tab.x67.full K N tab), (1091, tab.r3853.full K N tab), (1098, tab.x190.full K N tab), (1099,
  tab.x8.full K N tab), (1112, tab.x85.full K N tab), (1120, tab.x65.full K N tab), (1158,
  tab.x80.full K N tab), (1164, tab.x78.full K N tab), (1174, tab.x47.full K N tab), (1177,
  tab.x14.full K N tab), (1190, tab.x112.full K N tab), (1219, tab.r3852.full K N tab), (1222,
  tab.x185.full K N tab), (1231, tab.x36.full K N tab), (1232, tab.x38.full K N tab), (1238,
  tab.x39.full K N tab), (1248, tab.x51.full K N tab), (1256, tab.x31.full K N tab), (1285,
  tab.x105.full K N tab), (1289, tab.x43.full K N tab), (1329, tab.x228.full K N tab), (1337,
  tab.x151.full K N tab), (1352, tab.x101.full K N tab), (1385, tab.x13.full K N tab), (1397,
  tab.x79.full K N tab), (1402, tab.x177.full K N tab), (1406, tab.x15.full K N tab), (1423,
  tab.x32.full K N tab), (1432, tab.r3857.full K N tab), (1433, tab.r3856.full K N tab), (1455,
  tab.x37.full K N tab), (1480, tab.x11.full K N tab), (1483, tab.x75.full K N tab), (1560,
  tab.x131.full K N tab), (1566, tab.x49.full K N tab), (1570, tab.x76.full K N tab), (1576,
  tab.x30.full K N tab), (1577, tab.x102.full K N tab), (1616, tab.x95.full K N tab), (1620,
  tab.x96.full K N tab), (1654, tab.x70.full K N tab), (1658, tab.x53.full K N tab), (1690,
  tab.x62.full K N tab), (1698, tab.x44.full K N tab), (1704, tab.x138.full K N tab), (1742,
  tab.r3847.full K N tab), (1745, tab.x139.full K N tab), (1752, tab.x17.full K N tab), (1760,
  tab.x133.full K N tab), (1761, tab.x142.full K N tab), (1766, tab.x114.full K N tab), (1773,
  tab.x141.full K N tab), (1807, tab.x193.full K N tab), (1808, tab.x33.full K N tab), (1813,
  tab.x41.full K N tab), (1848, tab.x192.full K N tab), (1892, tab.x180.full K N tab), (1893,
  tab.x115.full K N tab), (1910, tab.x71.full K N tab), (1941, tab.r3850.full K N tab), (1943,
  tab.r3848.full K N tab)]

theorem match11_1_ok : (Nat.beq (bitsOf match11_1) match11_1_bits &&
    matchAll (renum K solPerm) (sol.f) match11_1) = true := by
  decide +kernel

theorem match11_1_vanish : RowsVanish bad value match11_1 :=
  ⟨x4_vanishes, x103_vanishes, x2_vanishes, x67_vanishes, r3853_vanishes, x190_vanishes,
  x8_vanishes, x85_vanishes, x65_vanishes, x80_vanishes, x78_vanishes, x47_vanishes, x14_vanishes,
  x112_vanishes, r3852_vanishes, x185_vanishes, x36_vanishes, x38_vanishes, x39_vanishes,
  x51_vanishes, x31_vanishes, x105_vanishes, x43_vanishes, x228_vanishes, x151_vanishes,
  x101_vanishes, x13_vanishes, x79_vanishes, x177_vanishes, x15_vanishes, x32_vanishes,
  r3857_vanishes, r3856_vanishes, x37_vanishes, x11_vanishes, x75_vanishes, x131_vanishes,
  x49_vanishes, x76_vanishes, x30_vanishes, x102_vanishes, x95_vanishes, x96_vanishes,
  x70_vanishes, x53_vanishes, x62_vanishes, x44_vanishes, x138_vanishes, r3847_vanishes,
  x139_vanishes, x17_vanishes, x133_vanishes, x142_vanishes, x114_vanishes, x141_vanishes,
  x193_vanishes, x33_vanishes, x41_vanishes, x192_vanishes, x180_vanishes, x115_vanishes,
  x71_vanishes, r3850_vanishes, r3848_vanishes, trivial⟩

-- the numbers of the certificates in the list `match11_2`
number_text match11_2_bits "
440420002902040480000001000000200020085400041004004000200009080400001100400800000000401088100200
0000200020008040000a000000000008040008000020000a230000800044040200000290010000002010010000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
00"

/-- Certificates with the numbers of their relations. -/
noncomputable def match11_2 : List (ℕ × Form) :=
  [(1968, tab.x94.full K N tab), (1980, tab.x92.full K N tab), (1989, tab.x24.full K N tab),
  (2016, tab.x66.full K N tab), (2028, tab.x116.full K N tab), (2031, tab.x54.full K N tab),
  (2033, tab.x117.full K N tab), (2057, tab.x147.full K N tab), (2066, tab.x63.full K N tab),
  (2074, tab.x86.full K N tab), (2078, tab.r3855.full K N tab), (2095, tab.x64.full K N tab),
  (2112, tab.x140.full K N tab), (2113, tab.x136.full K N tab), (2117, tab.x163.full K N tab),
  (2121, tab.x57.full K N tab), (2123, tab.x87.full K N tab), (2141, tab.x166.full K N tab),
  (2163, tab.x145.full K N tab), (2178, tab.x194.full K N tab), (2187, tab.x146.full K N tab),
  (2233, tab.x187.full K N tab), (2235, tab.x60.full K N tab), (2254, tab.x90.full K N tab),
  (2263, tab.x68.full K N tab), (2277, tab.r3845.full K N tab), (2293, tab.x74.full K N tab),
  (2321, tab.x153.full K N tab), (2332, tab.x170.full K N tab), (2339, tab.x169.full K N tab),
  (2343, tab.x144.full K N tab), (2348, tab.x206.full K N tab), (2358, tab.x205.full K N tab),
  (2395, tab.x135.full K N tab), (2406, tab.x150.full K N tab), (2416, tab.x197.full K N tab),
  (2420, tab.x137.full K N tab), (2442, tab.x204.full K N tab), (2451, tab.x165.full K N tab),
  (2456, tab.x199.full K N tab), (2459, tab.x183.full K N tab), (2477, tab.x132.full K N tab),
  (2494, tab.x167.full K N tab), (2506, tab.x223.full K N tab), (2516, tab.x155.full K N tab),
  (2522, tab.x42.full K N tab), (2538, tab.x130.full K N tab), (2540, tab.x69.full K N tab),
  (2542, tab.x164.full K N tab), (2547, tab.x111.full K N tab), (2557, tab.x158.full K N tab),
  (2573, tab.x195.full K N tab), (2600, tab.x77.full K N tab), (2631, tab.x160.full K N tab),
  (2634, tab.x157.full K N tab), (2642, tab.x154.full K N tab), (2649, tab.x172.full K N tab),
  (2656, tab.x134.full K N tab), (2659, tab.x216.full K N tab), (2661, tab.x182.full K N tab),
  (2677, tab.x91.full K N tab), (2682, tab.x207.full K N tab), (2690, tab.x107.full K N tab),
  (2694, tab.x171.full K N tab)]

theorem match11_2_ok : (Nat.beq (bitsOf match11_2) match11_2_bits &&
    matchAll (renum K solPerm) (sol.f) match11_2) = true := by
  decide +kernel

theorem match11_2_vanish : RowsVanish bad value match11_2 :=
  ⟨x94_vanishes, x92_vanishes, x24_vanishes, x66_vanishes, x116_vanishes, x54_vanishes,
  x117_vanishes, x147_vanishes, x63_vanishes, x86_vanishes, r3855_vanishes, x64_vanishes,
  x140_vanishes, x136_vanishes, x163_vanishes, x57_vanishes, x87_vanishes, x166_vanishes,
  x145_vanishes, x194_vanishes, x146_vanishes, x187_vanishes, x60_vanishes, x90_vanishes,
  x68_vanishes, r3845_vanishes, x74_vanishes, x153_vanishes, x170_vanishes, x169_vanishes,
  x144_vanishes, x206_vanishes, x205_vanishes, x135_vanishes, x150_vanishes, x197_vanishes,
  x137_vanishes, x204_vanishes, x165_vanishes, x199_vanishes, x183_vanishes, x132_vanishes,
  x167_vanishes, x223_vanishes, x155_vanishes, x42_vanishes, x130_vanishes, x69_vanishes,
  x164_vanishes, x111_vanishes, x158_vanishes, x195_vanishes, x77_vanishes, x160_vanishes,
  x157_vanishes, x154_vanishes, x172_vanishes, x134_vanishes, x216_vanishes, x182_vanishes,
  x91_vanishes, x207_vanishes, x107_vanishes, x171_vanishes, trivial⟩

-- the numbers of the certificates in the list `match11_3`
number_text match11_3_bits "
92a10116820000800c001020841000085000002a1040010001002000000120001300b000000101060a01000500000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def match11_3 : List (ℕ × Form) :=
  [(2704, tab.x213.full K N tab), (2706, tab.x179.full K N tab), (2720, tab.x93.full K N tab),
  (2729, tab.x149.full K N tab), (2731, tab.x148.full K N tab), (2737, tab.x212.full K N tab),
  (2738, tab.x200.full K N tab), (2744, tab.x208.full K N tab), (2752, tab.x159.full K N tab),
  (2780, tab.x174.full K N tab), (2781, tab.x173.full K N tab), (2783, tab.x201.full K N tab),
  (2792, tab.x168.full K N tab), (2793, tab.x184.full K N tab), (2796, tab.x203.full K N tab),
  (2813, tab.x220.full K N tab), (2816, tab.x211.full K N tab), (2845, tab.x210.full K N tab),
  (2856, tab.x156.full K N tab), (2872, tab.x219.full K N tab), (2886, tab.x227.full K N tab),
  (2892, tab.x226.full K N tab), (2897, tab.x209.full K N tab), (2899, tab.x56.full K N tab),
  (2901, tab.x161.full K N tab), (2924, tab.x218.full K N tab), (2926, tab.x215.full K N tab),
  (2931, tab.x214.full K N tab), (2948, tab.x89.full K N tab), (2954, tab.x58.full K N tab),
  (2959, tab.x35.full K N tab), (2965, tab.x198.full K N tab), (2972, tab.x196.full K N tab),
  (2986, tab.x217.full K N tab), (2987, tab.x48.full K N tab), (2999, tab.x178.full K N tab),
  (3017, tab.x129.full K N tab), (3023, tab.x224.full K N tab), (3025, tab.x222.full K N tab),
  (3026, tab.x221.full K N tab), (3028, tab.x50.full K N tab), (3032, tab.x152.full K N tab),
  (3040, tab.x181.full K N tab), (3045, tab.x122.full K N tab), (3047, tab.x162.full K N tab),
  (3049, tab.x225.full K N tab), (3052, tab.x175.full K N tab), (3055, tab.x124.full K N tab)]

theorem match11_3_ok : (Nat.beq (bitsOf match11_3) match11_3_bits &&
    matchAll (renum K solPerm) (sol.f) match11_3) = true := by
  decide +kernel

theorem match11_3_vanish : RowsVanish bad value match11_3 :=
  ⟨x213_vanishes, x179_vanishes, x93_vanishes, x149_vanishes, x148_vanishes, x212_vanishes,
  x200_vanishes, x208_vanishes, x159_vanishes, x174_vanishes, x173_vanishes, x201_vanishes,
  x168_vanishes, x184_vanishes, x203_vanishes, x220_vanishes, x211_vanishes, x210_vanishes,
  x156_vanishes, x219_vanishes, x227_vanishes, x226_vanishes, x209_vanishes, x56_vanishes,
  x161_vanishes, x218_vanishes, x215_vanishes, x214_vanishes, x89_vanishes, x58_vanishes,
  x35_vanishes, x198_vanishes, x196_vanishes, x217_vanishes, x48_vanishes, x178_vanishes,
  x129_vanishes, x224_vanishes, x222_vanishes, x221_vanishes, x50_vanishes, x152_vanishes,
  x181_vanishes, x122_vanishes, x162_vanishes, x225_vanishes, x175_vanishes, x124_vanishes,
  trivial⟩

theorem match11 :
    Bits (fun i => ((sol.f) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor (Nat.lor match11_0_bits match11_1_bits) (Nat.lor match11_2_bits match11_3_bits)) :=
  (((Bits.of_list _ match11_0_ok (match11_0_vanish))).or
    ((Bits.of_list _ match11_1_ok (match11_1_vanish)))).or
    (((Bits.of_list _ match11_2_ok (match11_2_vanish))).or
    ((Bits.of_list _ match11_3_ok (match11_3_vanish))))

end QED.FourLoop.LoopB.NumB.System
