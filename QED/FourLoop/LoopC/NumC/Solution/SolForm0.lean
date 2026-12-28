/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System.Vanish0
public import QED.FourLoop.LoopC.NumC.Solution.SolTab
public import QED.FourLoop.LoopB.RenumberText
public import QED.FourLoop.LoopC.NumC.Solution.SolPortion1
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored forms of the rows and the certificates, part 0

The stored forms are those of the certificates of the file
`QED.FourLoop.LoopC.NumC.System.Vanish0` in the new order of the columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `form0_0`
number_text form0_0_bits "
3efdfffffffffffff"

/-- Certificates with the numbers of their relations. -/
noncomputable def form0_0 : List (ℕ × Form) :=
  [(0, System.tab.d0.full System.K N System.tab), (1, System.tab.d1.full System.K N System.tab),
  (2, System.tab.d2.full System.K N System.tab), (3, System.tab.d3.full System.K N System.tab),
  (4, System.tab.d4.full System.K N System.tab), (5, System.tab.d5.full System.K N System.tab),
  (6, System.tab.d6.full System.K N System.tab), (7, System.tab.d7.full System.K N System.tab),
  (8, System.tab.d8.full System.K N System.tab), (9, System.tab.d9.full System.K N System.tab),
  (10, System.tab.d10.full System.K N System.tab), (11, System.tab.d11.full System.K N
  System.tab), (12, System.tab.d12.full System.K N System.tab), (13, System.tab.d13.full System.K
  N System.tab), (14, System.tab.d14.full System.K N System.tab), (15, System.tab.d15.full
  System.K N System.tab), (16, System.tab.d16.full System.K N System.tab), (17,
  System.tab.d17.full System.K N System.tab), (18, System.tab.d18.full System.K N System.tab),
  (19, System.tab.d19.full System.K N System.tab), (20, System.tab.d20.full System.K N
  System.tab), (21, System.tab.d21.full System.K N System.tab), (22, System.tab.d22.full System.K
  N System.tab), (23, System.tab.d23.full System.K N System.tab), (24, System.tab.d24.full
  System.K N System.tab), (25, System.tab.d25.full System.K N System.tab), (26,
  System.tab.d26.full System.K N System.tab), (27, System.tab.d27.full System.K N System.tab),
  (28, System.tab.d28.full System.K N System.tab), (29, System.tab.d29.full System.K N
  System.tab), (30, System.tab.d30.full System.K N System.tab), (31, System.tab.d31.full System.K
  N System.tab), (32, System.tab.d32.full System.K N System.tab), (33, System.tab.d33.full
  System.K N System.tab), (34, System.tab.d34.full System.K N System.tab), (35,
  System.tab.d35.full System.K N System.tab), (36, System.tab.d36.full System.K N System.tab),
  (37, System.tab.d37.full System.K N System.tab), (38, System.tab.d38.full System.K N
  System.tab), (39, System.tab.d39.full System.K N System.tab), (40, System.tab.d40.full System.K
  N System.tab), (41, System.tab.d41.full System.K N System.tab), (42, System.tab.d42.full
  System.K N System.tab), (43, System.tab.d43.full System.K N System.tab), (44,
  System.tab.d44.full System.K N System.tab), (45, System.tab.d45.full System.K N System.tab),
  (46, System.tab.d46.full System.K N System.tab), (47, System.tab.d47.full System.K N
  System.tab), (48, System.tab.d48.full System.K N System.tab), (49, System.tab.d49.full System.K
  N System.tab), (50, System.tab.d50.full System.K N System.tab), (51, System.tab.d51.full
  System.K N System.tab), (52, System.tab.d52.full System.K N System.tab), (54,
  System.tab.d54.full System.K N System.tab), (55, System.tab.d55.full System.K N System.tab),
  (56, System.tab.d56.full System.K N System.tab), (57, System.tab.d57.full System.K N
  System.tab), (58, System.tab.d58.full System.K N System.tab), (59, System.tab.d59.full System.K
  N System.tab), (61, System.tab.d61.full System.K N System.tab), (62, System.tab.d62.full
  System.K N System.tab), (63, System.tab.d63.full System.K N System.tab), (64,
  System.tab.d64.full System.K N System.tab), (65, System.tab.d65.full System.K N System.tab)]

theorem form0_0_ok : (Nat.beq (bitsOf form0_0) form0_0_bits &&
    matchPortion System.K N K M (digit16 map1) (renum K solPerm)
      (fun i => (rowTab i).F) form0_0) = true := by
  decide +kernel

theorem form0_0_vanish : RowsVanish bad System.value form0_0 :=
  ⟨System.d0_vanishes, System.d1_vanishes, System.d2_vanishes, System.d3_vanishes,
  System.d4_vanishes, System.d5_vanishes, System.d6_vanishes, System.d7_vanishes,
  System.d8_vanishes, System.d9_vanishes, System.d10_vanishes, System.d11_vanishes,
  System.d12_vanishes, System.d13_vanishes, System.d14_vanishes, System.d15_vanishes,
  System.d16_vanishes, System.d17_vanishes, System.d18_vanishes, System.d19_vanishes,
  System.d20_vanishes, System.d21_vanishes, System.d22_vanishes, System.d23_vanishes,
  System.d24_vanishes, System.d25_vanishes, System.d26_vanishes, System.d27_vanishes,
  System.d28_vanishes, System.d29_vanishes, System.d30_vanishes, System.d31_vanishes,
  System.d32_vanishes, System.d33_vanishes, System.d34_vanishes, System.d35_vanishes,
  System.d36_vanishes, System.d37_vanishes, System.d38_vanishes, System.d39_vanishes,
  System.d40_vanishes, System.d41_vanishes, System.d42_vanishes, System.d43_vanishes,
  System.d44_vanishes, System.d45_vanishes, System.d46_vanishes, System.d47_vanishes,
  System.d48_vanishes, System.d49_vanishes, System.d50_vanishes, System.d51_vanishes,
  System.d52_vanishes, System.d54_vanishes, System.d55_vanishes, System.d56_vanishes,
  System.d57_vanishes, System.d58_vanishes, System.d59_vanishes, System.d61_vanishes,
  System.d62_vanishes, System.d63_vanishes, System.d64_vanishes, System.d65_vanishes, trivial⟩

-- the numbers of the certificates in the list `form0_1`
number_text form0_1_bits "
ea7febebbebfdffffe7c0000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def form0_1 : List (ℕ × Form) :=
  [(66, System.tab.d66.full System.K N System.tab), (67, System.tab.d67.full System.K N
  System.tab), (68, System.tab.d68.full System.K N System.tab), (69, System.tab.d69.full System.K
  N System.tab), (70, System.tab.d70.full System.K N System.tab), (73, System.tab.d73.full
  System.K N System.tab), (74, System.tab.d74.full System.K N System.tab), (75,
  System.tab.d75.full System.K N System.tab), (76, System.tab.d76.full System.K N System.tab),
  (77, System.tab.d77.full System.K N System.tab), (78, System.tab.d78.full System.K N
  System.tab), (79, System.tab.d79.full System.K N System.tab), (80, System.tab.d80.full System.K
  N System.tab), (81, System.tab.d81.full System.K N System.tab), (82, System.tab.d82.full
  System.K N System.tab), (83, System.tab.d83.full System.K N System.tab), (84,
  System.tab.d84.full System.K N System.tab), (85, System.tab.d85.full System.K N System.tab),
  (86, System.tab.d86.full System.K N System.tab), (87, System.tab.d87.full System.K N
  System.tab), (88, System.tab.d88.full System.K N System.tab), (89, System.tab.d89.full System.K
  N System.tab), (90, System.tab.d90.full System.K N System.tab), (91, System.tab.d91.full
  System.K N System.tab), (92, System.tab.d92.full System.K N System.tab), (94,
  System.tab.d94.full System.K N System.tab), (95, System.tab.d95.full System.K N System.tab),
  (96, System.tab.d96.full System.K N System.tab), (97, System.tab.d97.full System.K N
  System.tab), (98, System.tab.d98.full System.K N System.tab), (99, System.tab.d99.full System.K
  N System.tab), (100, System.tab.d100.full System.K N System.tab), (101, System.tab.d101.full
  System.K N System.tab), (103, System.tab.d103.full System.K N System.tab), (105,
  System.tab.d105.full System.K N System.tab), (106, System.tab.d106.full System.K N System.tab),
  (107, System.tab.d107.full System.K N System.tab), (108, System.tab.d108.full System.K N
  System.tab), (109, System.tab.d109.full System.K N System.tab), (111, System.tab.d111.full
  System.K N System.tab), (112, System.tab.d112.full System.K N System.tab), (113,
  System.tab.d113.full System.K N System.tab), (115, System.tab.d115.full System.K N System.tab),
  (117, System.tab.d117.full System.K N System.tab), (118, System.tab.d118.full System.K N
  System.tab), (119, System.tab.d119.full System.K N System.tab), (120, System.tab.d120.full
  System.K N System.tab), (121, System.tab.d121.full System.K N System.tab), (123,
  System.tab.d123.full System.K N System.tab), (125, System.tab.d125.full System.K N System.tab),
  (126, System.tab.d126.full System.K N System.tab), (127, System.tab.d127.full System.K N
  System.tab), (128, System.tab.d128.full System.K N System.tab), (129, System.tab.d129.full
  System.K N System.tab), (130, System.tab.d130.full System.K N System.tab), (131,
  System.tab.d131.full System.K N System.tab), (132, System.tab.d132.full System.K N System.tab),
  (133, System.tab.d133.full System.K N System.tab), (134, System.tab.d134.full System.K N
  System.tab), (137, System.tab.d137.full System.K N System.tab), (139, System.tab.d139.full
  System.K N System.tab), (141, System.tab.d141.full System.K N System.tab), (142,
  System.tab.d142.full System.K N System.tab), (143, System.tab.d143.full System.K N System.tab)]

theorem form0_1_ok : (Nat.beq (bitsOf form0_1) form0_1_bits &&
    matchPortion System.K N K M (digit16 map1) (renum K solPerm)
      (fun i => (rowTab i).F) form0_1) = true := by
  decide +kernel

theorem form0_1_vanish : RowsVanish bad System.value form0_1 :=
  ⟨System.d66_vanishes, System.d67_vanishes, System.d68_vanishes, System.d69_vanishes,
  System.d70_vanishes, System.d73_vanishes, System.d74_vanishes, System.d75_vanishes,
  System.d76_vanishes, System.d77_vanishes, System.d78_vanishes, System.d79_vanishes,
  System.d80_vanishes, System.d81_vanishes, System.d82_vanishes, System.d83_vanishes,
  System.d84_vanishes, System.d85_vanishes, System.d86_vanishes, System.d87_vanishes,
  System.d88_vanishes, System.d89_vanishes, System.d90_vanishes, System.d91_vanishes,
  System.d92_vanishes, System.d94_vanishes, System.d95_vanishes, System.d96_vanishes,
  System.d97_vanishes, System.d98_vanishes, System.d99_vanishes, System.d100_vanishes,
  System.d101_vanishes, System.d103_vanishes, System.d105_vanishes, System.d106_vanishes,
  System.d107_vanishes, System.d108_vanishes, System.d109_vanishes, System.d111_vanishes,
  System.d112_vanishes, System.d113_vanishes, System.d115_vanishes, System.d117_vanishes,
  System.d118_vanishes, System.d119_vanishes, System.d120_vanishes, System.d121_vanishes,
  System.d123_vanishes, System.d125_vanishes, System.d126_vanishes, System.d127_vanishes,
  System.d128_vanishes, System.d129_vanishes, System.d130_vanishes, System.d131_vanishes,
  System.d132_vanishes, System.d133_vanishes, System.d134_vanishes, System.d137_vanishes,
  System.d139_vanishes, System.d141_vanishes, System.d142_vanishes, System.d143_vanishes, trivial⟩

-- the numbers of the certificates in the list `form0_2`
number_text form0_2_bits "
fbffffffffffffbd000000000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def form0_2 : List (ℕ × Form) :=
  [(144, System.tab.d144.full System.K N System.tab), (146, System.tab.d146.full System.K N
  System.tab), (147, System.tab.d147.full System.K N System.tab), (148, System.tab.d148.full
  System.K N System.tab), (149, System.tab.d149.full System.K N System.tab), (151,
  System.tab.d151.full System.K N System.tab), (152, System.tab.d152.full System.K N System.tab),
  (153, System.tab.d153.full System.K N System.tab), (154, System.tab.d154.full System.K N
  System.tab), (155, System.tab.d155.full System.K N System.tab), (156, System.tab.d156.full
  System.K N System.tab), (157, System.tab.d157.full System.K N System.tab), (158,
  System.tab.d158.full System.K N System.tab), (159, System.tab.d159.full System.K N System.tab),
  (160, System.tab.d160.full System.K N System.tab), (161, System.tab.d161.full System.K N
  System.tab), (162, System.tab.d162.full System.K N System.tab), (163, System.tab.d163.full
  System.K N System.tab), (164, System.tab.d164.full System.K N System.tab), (165,
  System.tab.d165.full System.K N System.tab), (166, System.tab.d166.full System.K N System.tab),
  (167, System.tab.d167.full System.K N System.tab), (168, System.tab.d168.full System.K N
  System.tab), (169, System.tab.d169.full System.K N System.tab), (170, System.tab.d170.full
  System.K N System.tab), (171, System.tab.d171.full System.K N System.tab), (172,
  System.tab.d172.full System.K N System.tab), (173, System.tab.d173.full System.K N System.tab),
  (174, System.tab.d174.full System.K N System.tab), (175, System.tab.d175.full System.K N
  System.tab), (176, System.tab.d176.full System.K N System.tab), (177, System.tab.d177.full
  System.K N System.tab), (178, System.tab.d178.full System.K N System.tab), (179,
  System.tab.d179.full System.K N System.tab), (180, System.tab.d180.full System.K N System.tab),
  (181, System.tab.d181.full System.K N System.tab), (182, System.tab.d182.full System.K N
  System.tab), (183, System.tab.d183.full System.K N System.tab), (184, System.tab.d184.full
  System.K N System.tab), (185, System.tab.d185.full System.K N System.tab), (186,
  System.tab.d186.full System.K N System.tab), (187, System.tab.d187.full System.K N System.tab),
  (188, System.tab.d188.full System.K N System.tab), (189, System.tab.d189.full System.K N
  System.tab), (190, System.tab.d190.full System.K N System.tab), (191, System.tab.d191.full
  System.K N System.tab), (192, System.tab.d192.full System.K N System.tab), (193,
  System.tab.d193.full System.K N System.tab), (194, System.tab.d194.full System.K N System.tab),
  (195, System.tab.d195.full System.K N System.tab), (196, System.tab.d196.full System.K N
  System.tab), (197, System.tab.d197.full System.K N System.tab), (198, System.tab.d198.full
  System.K N System.tab), (199, System.tab.d199.full System.K N System.tab), (200,
  System.tab.d200.full System.K N System.tab), (201, System.tab.d201.full System.K N System.tab),
  (203, System.tab.d203.full System.K N System.tab), (204, System.tab.d204.full System.K N
  System.tab), (205, System.tab.d205.full System.K N System.tab), (206, System.tab.d206.full
  System.K N System.tab), (207, System.tab.d207.full System.K N System.tab)]

theorem form0_2_ok : (Nat.beq (bitsOf form0_2) form0_2_bits &&
    matchPortion System.K N K M (digit16 map1) (renum K solPerm)
      (fun i => (rowTab i).F) form0_2) = true := by
  decide +kernel

theorem form0_2_vanish : RowsVanish bad System.value form0_2 :=
  ⟨System.d144_vanishes, System.d146_vanishes, System.d147_vanishes, System.d148_vanishes,
  System.d149_vanishes, System.d151_vanishes, System.d152_vanishes, System.d153_vanishes,
  System.d154_vanishes, System.d155_vanishes, System.d156_vanishes, System.d157_vanishes,
  System.d158_vanishes, System.d159_vanishes, System.d160_vanishes, System.d161_vanishes,
  System.d162_vanishes, System.d163_vanishes, System.d164_vanishes, System.d165_vanishes,
  System.d166_vanishes, System.d167_vanishes, System.d168_vanishes, System.d169_vanishes,
  System.d170_vanishes, System.d171_vanishes, System.d172_vanishes, System.d173_vanishes,
  System.d174_vanishes, System.d175_vanishes, System.d176_vanishes, System.d177_vanishes,
  System.d178_vanishes, System.d179_vanishes, System.d180_vanishes, System.d181_vanishes,
  System.d182_vanishes, System.d183_vanishes, System.d184_vanishes, System.d185_vanishes,
  System.d186_vanishes, System.d187_vanishes, System.d188_vanishes, System.d189_vanishes,
  System.d190_vanishes, System.d191_vanishes, System.d192_vanishes, System.d193_vanishes,
  System.d194_vanishes, System.d195_vanishes, System.d196_vanishes, System.d197_vanishes,
  System.d198_vanishes, System.d199_vanishes, System.d200_vanishes, System.d201_vanishes,
  System.d203_vanishes, System.d204_vanishes, System.d205_vanishes, System.d206_vanishes,
  System.d207_vanishes, trivial⟩

theorem form0 :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor form0_0_bits (Nat.lor form0_1_bits form0_2_bits)) :=
  ((Bits.of_portion portion1 _ form0_0_ok (form0_0_vanish))).or
    (((Bits.of_portion portion1 _ form0_1_ok (form0_1_vanish))).or
    ((Bits.of_portion portion1 _ form0_2_ok (form0_2_vanish))))

end QED.FourLoop.LoopC.NumC.Solution
