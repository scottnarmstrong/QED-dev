/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.Vanish0
public import QED.FourLoop.LoopB.NumB.System.SolTab
public import QED.FourLoop.LoopB.RenumberText
public meta import QED.FourLoop.LoopB.RenumberText

/-!
# The stored forms of the rows and the certificates, part 0

The stored forms are those of the certificates of the file `Vanish0` in the new order of the
columns, so they tend to zero.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopB.NumB.System

variable {bad : Finset ℝ}

-- the numbers of the certificates in the list `form0_0`
number_text form0_0_bits "
ffffffffffffffff"

/-- Certificates with the numbers of their relations. -/
noncomputable def form0_0 : List (ℕ × Form) :=
  [(0, tab.d0.full K N tab), (1, tab.d1.full K N tab), (2, tab.d2.full K N tab), (3, tab.d3.full K
  N tab), (4, tab.d4.full K N tab), (5, tab.d5.full K N tab), (6, tab.d6.full K N tab), (7,
  tab.d7.full K N tab), (8, tab.d8.full K N tab), (9, tab.d9.full K N tab), (10, tab.d10.full K N
  tab), (11, tab.d11.full K N tab), (12, tab.d12.full K N tab), (13, tab.d13.full K N tab), (14,
  tab.d14.full K N tab), (15, tab.d15.full K N tab), (16, tab.d16.full K N tab), (17, tab.d17.full
  K N tab), (18, tab.d18.full K N tab), (19, tab.d19.full K N tab), (20, tab.d20.full K N tab),
  (21, tab.d21.full K N tab), (22, tab.d22.full K N tab), (23, tab.d23.full K N tab), (24,
  tab.d24.full K N tab), (25, tab.d25.full K N tab), (26, tab.d26.full K N tab), (27, tab.d27.full
  K N tab), (28, tab.d28.full K N tab), (29, tab.d29.full K N tab), (30, tab.d30.full K N tab),
  (31, tab.d31.full K N tab), (32, tab.d32.full K N tab), (33, tab.d33.full K N tab), (34,
  tab.d34.full K N tab), (35, tab.d35.full K N tab), (36, tab.d36.full K N tab), (37, tab.d37.full
  K N tab), (38, tab.d38.full K N tab), (39, tab.d39.full K N tab), (40, tab.d40.full K N tab),
  (41, tab.d41.full K N tab), (42, tab.d42.full K N tab), (43, tab.d43.full K N tab), (44,
  tab.d44.full K N tab), (45, tab.d45.full K N tab), (46, tab.d46.full K N tab), (47, tab.d47.full
  K N tab), (48, tab.d48.full K N tab), (49, tab.d49.full K N tab), (50, tab.d50.full K N tab),
  (51, tab.d51.full K N tab), (52, tab.d52.full K N tab), (53, tab.d53.full K N tab), (54,
  tab.d54.full K N tab), (55, tab.d55.full K N tab), (56, tab.d56.full K N tab), (57, tab.d57.full
  K N tab), (58, tab.d58.full K N tab), (59, tab.d59.full K N tab), (60, tab.d60.full K N tab),
  (61, tab.d61.full K N tab), (62, tab.d62.full K N tab), (63, tab.d63.full K N tab)]

theorem form0_0_ok : (Nat.beq (bitsOf form0_0) form0_0_bits &&
    matchAll (renum K solPerm) (fun i => (rowTab i).F) form0_0) = true := by
  decide +kernel

theorem form0_0_vanish : RowsVanish bad value form0_0 :=
  ⟨d0_vanishes, d1_vanishes, d2_vanishes, d3_vanishes, d4_vanishes, d5_vanishes, d6_vanishes,
  d7_vanishes, d8_vanishes, d9_vanishes, d10_vanishes, d11_vanishes, d12_vanishes, d13_vanishes,
  d14_vanishes, d15_vanishes, d16_vanishes, d17_vanishes, d18_vanishes, d19_vanishes,
  d20_vanishes, d21_vanishes, d22_vanishes, d23_vanishes, d24_vanishes, d25_vanishes,
  d26_vanishes, d27_vanishes, d28_vanishes, d29_vanishes, d30_vanishes, d31_vanishes,
  d32_vanishes, d33_vanishes, d34_vanishes, d35_vanishes, d36_vanishes, d37_vanishes,
  d38_vanishes, d39_vanishes, d40_vanishes, d41_vanishes, d42_vanishes, d43_vanishes,
  d44_vanishes, d45_vanishes, d46_vanishes, d47_vanishes, d48_vanishes, d49_vanishes,
  d50_vanishes, d51_vanishes, d52_vanishes, d53_vanishes, d54_vanishes, d55_vanishes,
  d56_vanishes, d57_vanishes, d58_vanishes, d59_vanishes, d60_vanishes, d61_vanishes,
  d62_vanishes, d63_vanishes, trivial⟩

-- the numbers of the certificates in the list `form0_1`
number_text form0_1_bits "
ffffffffffffffff0000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def form0_1 : List (ℕ × Form) :=
  [(64, tab.d64.full K N tab), (65, tab.d65.full K N tab), (66, tab.d66.full K N tab), (67,
  tab.d67.full K N tab), (68, tab.d68.full K N tab), (69, tab.d69.full K N tab), (70, tab.d70.full
  K N tab), (71, tab.d71.full K N tab), (72, tab.d72.full K N tab), (73, tab.d73.full K N tab),
  (74, tab.d74.full K N tab), (75, tab.d75.full K N tab), (76, tab.d76.full K N tab), (77,
  tab.d77.full K N tab), (78, tab.d78.full K N tab), (79, tab.d79.full K N tab), (80, tab.d80.full
  K N tab), (81, tab.d81.full K N tab), (82, tab.d82.full K N tab), (83, tab.d83.full K N tab),
  (84, tab.d84.full K N tab), (85, tab.d85.full K N tab), (86, tab.d86.full K N tab), (87,
  tab.d87.full K N tab), (88, tab.d88.full K N tab), (89, tab.d89.full K N tab), (90, tab.d90.full
  K N tab), (91, tab.d91.full K N tab), (92, tab.d92.full K N tab), (93, tab.d93.full K N tab),
  (94, tab.d94.full K N tab), (95, tab.d95.full K N tab), (96, tab.d96.full K N tab), (97,
  tab.d97.full K N tab), (98, tab.d98.full K N tab), (99, tab.d99.full K N tab), (100,
  tab.d100.full K N tab), (101, tab.d101.full K N tab), (102, tab.d102.full K N tab), (103,
  tab.d103.full K N tab), (104, tab.d104.full K N tab), (105, tab.d105.full K N tab), (106,
  tab.d106.full K N tab), (107, tab.d107.full K N tab), (108, tab.d108.full K N tab), (109,
  tab.d109.full K N tab), (110, tab.d110.full K N tab), (111, tab.d111.full K N tab), (112,
  tab.d112.full K N tab), (113, tab.d113.full K N tab), (114, tab.d114.full K N tab), (115,
  tab.d115.full K N tab), (116, tab.d116.full K N tab), (117, tab.d117.full K N tab), (118,
  tab.d118.full K N tab), (119, tab.d119.full K N tab), (120, tab.d120.full K N tab), (121,
  tab.d121.full K N tab), (122, tab.d122.full K N tab), (123, tab.d123.full K N tab), (124,
  tab.d124.full K N tab), (125, tab.d125.full K N tab), (126, tab.d126.full K N tab), (127,
  tab.d127.full K N tab)]

theorem form0_1_ok : (Nat.beq (bitsOf form0_1) form0_1_bits &&
    matchAll (renum K solPerm) (fun i => (rowTab i).F) form0_1) = true := by
  decide +kernel

theorem form0_1_vanish : RowsVanish bad value form0_1 :=
  ⟨d64_vanishes, d65_vanishes, d66_vanishes, d67_vanishes, d68_vanishes, d69_vanishes,
  d70_vanishes, d71_vanishes, d72_vanishes, d73_vanishes, d74_vanishes, d75_vanishes,
  d76_vanishes, d77_vanishes, d78_vanishes, d79_vanishes, d80_vanishes, d81_vanishes,
  d82_vanishes, d83_vanishes, d84_vanishes, d85_vanishes, d86_vanishes, d87_vanishes,
  d88_vanishes, d89_vanishes, d90_vanishes, d91_vanishes, d92_vanishes, d93_vanishes,
  d94_vanishes, d95_vanishes, d96_vanishes, d97_vanishes, d98_vanishes, d99_vanishes,
  d100_vanishes, d101_vanishes, d102_vanishes, d103_vanishes, d104_vanishes, d105_vanishes,
  d106_vanishes, d107_vanishes, d108_vanishes, d109_vanishes, d110_vanishes, d111_vanishes,
  d112_vanishes, d113_vanishes, d114_vanishes, d115_vanishes, d116_vanishes, d117_vanishes,
  d118_vanishes, d119_vanishes, d120_vanishes, d121_vanishes, d122_vanishes, d123_vanishes,
  d124_vanishes, d125_vanishes, d126_vanishes, d127_vanishes, trivial⟩

-- the numbers of the certificates in the list `form0_2`
number_text form0_2_bits "
7ffffff00000000000000000000000000000000"

/-- Certificates with the numbers of their relations. -/
noncomputable def form0_2 : List (ℕ × Form) :=
  [(128, tab.d128.full K N tab), (129, tab.d129.full K N tab), (130, tab.d130.full K N tab), (131,
  tab.d131.full K N tab), (132, tab.d132.full K N tab), (133, tab.d133.full K N tab), (134,
  tab.d134.full K N tab), (135, tab.d135.full K N tab), (136, tab.d136.full K N tab), (137,
  tab.d137.full K N tab), (138, tab.d138.full K N tab), (139, tab.d139.full K N tab), (140,
  tab.d140.full K N tab), (141, tab.d141.full K N tab), (142, tab.d142.full K N tab), (143,
  tab.d143.full K N tab), (144, tab.d144.full K N tab), (145, tab.d145.full K N tab), (146,
  tab.d146.full K N tab), (147, tab.d147.full K N tab), (148, tab.d148.full K N tab), (149,
  tab.d149.full K N tab), (150, tab.d150.full K N tab), (151, tab.d151.full K N tab), (152,
  tab.d152.full K N tab), (153, tab.d153.full K N tab), (154, tab.d154.full K N tab)]

theorem form0_2_ok : (Nat.beq (bitsOf form0_2) form0_2_bits &&
    matchAll (renum K solPerm) (fun i => (rowTab i).F) form0_2) = true := by
  decide +kernel

theorem form0_2_vanish : RowsVanish bad value form0_2 :=
  ⟨d128_vanishes, d129_vanishes, d130_vanishes, d131_vanishes, d132_vanishes, d133_vanishes,
  d134_vanishes, d135_vanishes, d136_vanishes, d137_vanishes, d138_vanishes, d139_vanishes,
  d140_vanishes, d141_vanishes, d142_vanishes, d143_vanishes, d144_vanishes, d145_vanishes,
  d146_vanishes, d147_vanishes, d148_vanishes, d149_vanishes, d150_vanishes, d151_vanishes,
  d152_vanishes, d153_vanishes, d154_vanishes, trivial⟩

theorem form0 :
    Bits (fun i => ((fun i => (rowTab i).F) i).Vanishes bad (renamed (renum K solPerm) value))
      (Nat.lor form0_0_bits (Nat.lor form0_1_bits form0_2_bits)) :=
  ((Bits.of_list _ form0_0_ok (form0_0_vanish))).or
    (((Bits.of_list _ form0_1_ok (form0_1_vanish))).or
    ((Bits.of_list _ form0_2_ok (form0_2_vanish))))

end QED.FourLoop.LoopB.NumB.System
