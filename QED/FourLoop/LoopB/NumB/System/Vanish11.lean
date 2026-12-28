/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.Ready
public import QED.FourLoop.LoopB.NumB.System.Rows27
public import QED.FourLoop.LoopB.NumB.System.Rows28
public import QED.FourLoop.LoopB.NumB.System.Rows29
public import QED.FourLoop.LoopB.NumB.System.Rows30
public import QED.FourLoop.LoopB.NumB.System.Rows31

/-!
# The relations of the certificates at `d = 4`, part 11

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopB.NumB.System

variable {bad : Finset ℝ}

theorem r3845_vanishes : (tab.r3845.full K N tab).Vanishes bad value :=
  r3845_ok.vanishes tab_ready (by decide +kernel)

theorem r3847_vanishes : (tab.r3847.full K N tab).Vanishes bad value :=
  r3847_ok.vanishes tab_ready (by decide +kernel)

theorem r3848_vanishes : (tab.r3848.full K N tab).Vanishes bad value :=
  r3848_ok.vanishes tab_ready (by decide +kernel)

theorem r3850_vanishes : (tab.r3850.full K N tab).Vanishes bad value :=
  r3850_ok.vanishes tab_ready (by decide +kernel)

theorem r3852_vanishes : (tab.r3852.full K N tab).Vanishes bad value :=
  r3852_ok.vanishes tab_ready (by decide +kernel)

theorem r3853_vanishes : (tab.r3853.full K N tab).Vanishes bad value :=
  r3853_ok.vanishes tab_ready (by decide +kernel)

theorem r3855_vanishes : (tab.r3855.full K N tab).Vanishes bad value :=
  r3855_ok.vanishes tab_ready (by decide +kernel)

theorem r3856_vanishes : (tab.r3856.full K N tab).Vanishes bad value :=
  r3856_ok.vanishes tab_ready (by decide +kernel)

theorem r3857_vanishes : (tab.r3857.full K N tab).Vanishes bad value :=
  r3857_ok.vanishes tab_ready (by decide +kernel)

theorem r3858_vanishes : (tab.r3858.full K N tab).Vanishes bad value :=
  r3858_ok.vanishes tab_ready (by decide +kernel)

theorem x0_vanishes : (tab.x0.full K N tab).Vanishes bad value :=
  x0_ok.vanishes tab_ready (by decide +kernel)

theorem x1_vanishes : (tab.x1.full K N tab).Vanishes bad value :=
  x1_ok.vanishes tab_ready (by decide +kernel)

theorem x2_vanishes : (tab.x2.full K N tab).Vanishes bad value :=
  x2_ok.vanishes tab_ready (by decide +kernel)

theorem x3_vanishes : (tab.x3.full K N tab).Vanishes bad value :=
  x3_ok.vanishes tab_ready (by decide +kernel)

theorem x4_vanishes : (tab.x4.full K N tab).Vanishes bad value :=
  x4_ok.vanishes tab_ready (by decide +kernel)

theorem x5_vanishes : (tab.x5.full K N tab).Vanishes bad value :=
  x5_ok.vanishes tab_ready (by decide +kernel)

theorem x6_vanishes : (tab.x6.full K N tab).Vanishes bad value :=
  x6_ok.vanishes tab_ready (by decide +kernel)

theorem x7_vanishes : (tab.x7.full K N tab).Vanishes bad value :=
  x7_ok.vanishes tab_ready (by decide +kernel)

theorem x8_vanishes : (tab.x8.full K N tab).Vanishes bad value :=
  x8_ok.vanishes tab_ready (by decide +kernel)

theorem x9_vanishes : (tab.x9.full K N tab).Vanishes bad value :=
  x9_ok.vanishes tab_ready (by decide +kernel)

theorem x10_vanishes : (tab.x10.full K N tab).Vanishes bad value :=
  x10_ok.vanishes tab_ready (by decide +kernel)

theorem x11_vanishes : (tab.x11.full K N tab).Vanishes bad value :=
  x11_ok.vanishes tab_ready (by decide +kernel)

theorem x12_vanishes : (tab.x12.full K N tab).Vanishes bad value :=
  x12_ok.vanishes tab_ready (by decide +kernel)

theorem x13_vanishes : (tab.x13.full K N tab).Vanishes bad value :=
  x13_ok.vanishes tab_ready (by decide +kernel)

theorem x14_vanishes : (tab.x14.full K N tab).Vanishes bad value :=
  x14_ok.vanishes tab_ready (by decide +kernel)

theorem x15_vanishes : (tab.x15.full K N tab).Vanishes bad value :=
  x15_ok.vanishes tab_ready (by decide +kernel)

theorem x16_vanishes : (tab.x16.full K N tab).Vanishes bad value :=
  x16_ok.vanishes tab_ready (by decide +kernel)

theorem x17_vanishes : (tab.x17.full K N tab).Vanishes bad value :=
  x17_ok.vanishes tab_ready (by decide +kernel)

theorem x18_vanishes : (tab.x18.full K N tab).Vanishes bad value :=
  x18_ok.vanishes tab_ready (by decide +kernel)

theorem x19_vanishes : (tab.x19.full K N tab).Vanishes bad value :=
  x19_ok.vanishes tab_ready (by decide +kernel)

theorem x20_vanishes : (tab.x20.full K N tab).Vanishes bad value :=
  x20_ok.vanishes tab_ready (by decide +kernel)

theorem x21_vanishes : (tab.x21.full K N tab).Vanishes bad value :=
  x21_ok.vanishes tab_ready (by decide +kernel)

theorem x22_vanishes : (tab.x22.full K N tab).Vanishes bad value :=
  x22_ok.vanishes tab_ready (by decide +kernel)

theorem x23_vanishes : (tab.x23.full K N tab).Vanishes bad value :=
  x23_ok.vanishes tab_ready (by decide +kernel)

theorem x24_vanishes : (tab.x24.full K N tab).Vanishes bad value :=
  x24_ok.vanishes tab_ready (by decide +kernel)

theorem x25_vanishes : (tab.x25.full K N tab).Vanishes bad value :=
  x25_ok.vanishes tab_ready (by decide +kernel)

theorem x26_vanishes : (tab.x26.full K N tab).Vanishes bad value :=
  x26_ok.vanishes tab_ready (by decide +kernel)

theorem x27_vanishes : (tab.x27.full K N tab).Vanishes bad value :=
  x27_ok.vanishes tab_ready (by decide +kernel)

theorem x28_vanishes : (tab.x28.full K N tab).Vanishes bad value :=
  x28_ok.vanishes tab_ready (by decide +kernel)

theorem x29_vanishes : (tab.x29.full K N tab).Vanishes bad value :=
  x29_ok.vanishes tab_ready (by decide +kernel)

theorem x30_vanishes : (tab.x30.full K N tab).Vanishes bad value :=
  x30_ok.vanishes tab_ready (by decide +kernel)

theorem x31_vanishes : (tab.x31.full K N tab).Vanishes bad value :=
  x31_ok.vanishes tab_ready (by decide +kernel)

theorem x32_vanishes : (tab.x32.full K N tab).Vanishes bad value :=
  x32_ok.vanishes tab_ready (by decide +kernel)

theorem x33_vanishes : (tab.x33.full K N tab).Vanishes bad value :=
  x33_ok.vanishes tab_ready (by decide +kernel)

theorem x34_vanishes : (tab.x34.full K N tab).Vanishes bad value :=
  x34_ok.vanishes tab_ready (by decide +kernel)

theorem x35_vanishes : (tab.x35.full K N tab).Vanishes bad value :=
  x35_ok.vanishes tab_ready (by decide +kernel)

theorem x36_vanishes : (tab.x36.full K N tab).Vanishes bad value :=
  x36_ok.vanishes tab_ready (by decide +kernel)

theorem x37_vanishes : (tab.x37.full K N tab).Vanishes bad value :=
  x37_ok.vanishes tab_ready (by decide +kernel)

theorem x38_vanishes : (tab.x38.full K N tab).Vanishes bad value :=
  x38_ok.vanishes tab_ready (by decide +kernel)

theorem x39_vanishes : (tab.x39.full K N tab).Vanishes bad value :=
  x39_ok.vanishes tab_ready (by decide +kernel)

theorem x40_vanishes : (tab.x40.full K N tab).Vanishes bad value :=
  x40_ok.vanishes tab_ready (by decide +kernel)

theorem x41_vanishes : (tab.x41.full K N tab).Vanishes bad value :=
  x41_ok.vanishes tab_ready (by decide +kernel)

theorem x42_vanishes : (tab.x42.full K N tab).Vanishes bad value :=
  x42_ok.vanishes tab_ready (by decide +kernel)

theorem x43_vanishes : (tab.x43.full K N tab).Vanishes bad value :=
  x43_ok.vanishes tab_ready (by decide +kernel)

theorem x44_vanishes : (tab.x44.full K N tab).Vanishes bad value :=
  x44_ok.vanishes tab_ready (by decide +kernel)

theorem x45_vanishes : (tab.x45.full K N tab).Vanishes bad value :=
  x45_ok.vanishes tab_ready (by decide +kernel)

theorem x46_vanishes : (tab.x46.full K N tab).Vanishes bad value :=
  x46_ok.vanishes tab_ready (by decide +kernel)

theorem x47_vanishes : (tab.x47.full K N tab).Vanishes bad value :=
  x47_ok.vanishes tab_ready (by decide +kernel)

theorem x48_vanishes : (tab.x48.full K N tab).Vanishes bad value :=
  x48_ok.vanishes tab_ready (by decide +kernel)

theorem x49_vanishes : (tab.x49.full K N tab).Vanishes bad value :=
  x49_ok.vanishes tab_ready (by decide +kernel)

theorem x50_vanishes : (tab.x50.full K N tab).Vanishes bad value :=
  x50_ok.vanishes tab_ready (by decide +kernel)

theorem x51_vanishes : (tab.x51.full K N tab).Vanishes bad value :=
  x51_ok.vanishes tab_ready (by decide +kernel)

theorem x52_vanishes : (tab.x52.full K N tab).Vanishes bad value :=
  x52_ok.vanishes tab_ready (by decide +kernel)

theorem x53_vanishes : (tab.x53.full K N tab).Vanishes bad value :=
  x53_ok.vanishes tab_ready (by decide +kernel)

theorem x54_vanishes : (tab.x54.full K N tab).Vanishes bad value :=
  x54_ok.vanishes tab_ready (by decide +kernel)

theorem x55_vanishes : (tab.x55.full K N tab).Vanishes bad value :=
  x55_ok.vanishes tab_ready (by decide +kernel)

theorem x56_vanishes : (tab.x56.full K N tab).Vanishes bad value :=
  x56_ok.vanishes tab_ready (by decide +kernel)

theorem x57_vanishes : (tab.x57.full K N tab).Vanishes bad value :=
  x57_ok.vanishes tab_ready (by decide +kernel)

theorem x58_vanishes : (tab.x58.full K N tab).Vanishes bad value :=
  x58_ok.vanishes tab_ready (by decide +kernel)

theorem x59_vanishes : (tab.x59.full K N tab).Vanishes bad value :=
  x59_ok.vanishes tab_ready (by decide +kernel)

theorem x60_vanishes : (tab.x60.full K N tab).Vanishes bad value :=
  x60_ok.vanishes tab_ready (by decide +kernel)

theorem x61_vanishes : (tab.x61.full K N tab).Vanishes bad value :=
  x61_ok.vanishes tab_ready (by decide +kernel)

theorem x62_vanishes : (tab.x62.full K N tab).Vanishes bad value :=
  x62_ok.vanishes tab_ready (by decide +kernel)

theorem x63_vanishes : (tab.x63.full K N tab).Vanishes bad value :=
  x63_ok.vanishes tab_ready (by decide +kernel)

theorem x64_vanishes : (tab.x64.full K N tab).Vanishes bad value :=
  x64_ok.vanishes tab_ready (by decide +kernel)

theorem x65_vanishes : (tab.x65.full K N tab).Vanishes bad value :=
  x65_ok.vanishes tab_ready (by decide +kernel)

theorem x66_vanishes : (tab.x66.full K N tab).Vanishes bad value :=
  x66_ok.vanishes tab_ready (by decide +kernel)

theorem x67_vanishes : (tab.x67.full K N tab).Vanishes bad value :=
  x67_ok.vanishes tab_ready (by decide +kernel)

theorem x68_vanishes : (tab.x68.full K N tab).Vanishes bad value :=
  x68_ok.vanishes tab_ready (by decide +kernel)

theorem x69_vanishes : (tab.x69.full K N tab).Vanishes bad value :=
  x69_ok.vanishes tab_ready (by decide +kernel)

theorem x70_vanishes : (tab.x70.full K N tab).Vanishes bad value :=
  x70_ok.vanishes tab_ready (by decide +kernel)

theorem x71_vanishes : (tab.x71.full K N tab).Vanishes bad value :=
  x71_ok.vanishes tab_ready (by decide +kernel)

theorem x72_vanishes : (tab.x72.full K N tab).Vanishes bad value :=
  x72_ok.vanishes tab_ready (by decide +kernel)

theorem x73_vanishes : (tab.x73.full K N tab).Vanishes bad value :=
  x73_ok.vanishes tab_ready (by decide +kernel)

theorem x74_vanishes : (tab.x74.full K N tab).Vanishes bad value :=
  x74_ok.vanishes tab_ready (by decide +kernel)

theorem x75_vanishes : (tab.x75.full K N tab).Vanishes bad value :=
  x75_ok.vanishes tab_ready (by decide +kernel)

theorem x76_vanishes : (tab.x76.full K N tab).Vanishes bad value :=
  x76_ok.vanishes tab_ready (by decide +kernel)

theorem x77_vanishes : (tab.x77.full K N tab).Vanishes bad value :=
  x77_ok.vanishes tab_ready (by decide +kernel)

theorem x78_vanishes : (tab.x78.full K N tab).Vanishes bad value :=
  x78_ok.vanishes tab_ready (by decide +kernel)

theorem x79_vanishes : (tab.x79.full K N tab).Vanishes bad value :=
  x79_ok.vanishes tab_ready (by decide +kernel)

theorem x80_vanishes : (tab.x80.full K N tab).Vanishes bad value :=
  x80_ok.vanishes tab_ready (by decide +kernel)

theorem x81_vanishes : (tab.x81.full K N tab).Vanishes bad value :=
  x81_ok.vanishes tab_ready (by decide +kernel)

theorem x82_vanishes : (tab.x82.full K N tab).Vanishes bad value :=
  x82_ok.vanishes tab_ready (by decide +kernel)

theorem x83_vanishes : (tab.x83.full K N tab).Vanishes bad value :=
  x83_ok.vanishes tab_ready (by decide +kernel)

theorem x84_vanishes : (tab.x84.full K N tab).Vanishes bad value :=
  x84_ok.vanishes tab_ready (by decide +kernel)

theorem x85_vanishes : (tab.x85.full K N tab).Vanishes bad value :=
  x85_ok.vanishes tab_ready (by decide +kernel)

theorem x86_vanishes : (tab.x86.full K N tab).Vanishes bad value :=
  x86_ok.vanishes tab_ready (by decide +kernel)

theorem x87_vanishes : (tab.x87.full K N tab).Vanishes bad value :=
  x87_ok.vanishes tab_ready (by decide +kernel)

theorem x88_vanishes : (tab.x88.full K N tab).Vanishes bad value :=
  x88_ok.vanishes tab_ready (by decide +kernel)

theorem x89_vanishes : (tab.x89.full K N tab).Vanishes bad value :=
  x89_ok.vanishes tab_ready (by decide +kernel)

theorem x90_vanishes : (tab.x90.full K N tab).Vanishes bad value :=
  x90_ok.vanishes tab_ready (by decide +kernel)

theorem x91_vanishes : (tab.x91.full K N tab).Vanishes bad value :=
  x91_ok.vanishes tab_ready (by decide +kernel)

theorem x92_vanishes : (tab.x92.full K N tab).Vanishes bad value :=
  x92_ok.vanishes tab_ready (by decide +kernel)

theorem x93_vanishes : (tab.x93.full K N tab).Vanishes bad value :=
  x93_ok.vanishes tab_ready (by decide +kernel)

theorem x94_vanishes : (tab.x94.full K N tab).Vanishes bad value :=
  x94_ok.vanishes tab_ready (by decide +kernel)

theorem x95_vanishes : (tab.x95.full K N tab).Vanishes bad value :=
  x95_ok.vanishes tab_ready (by decide +kernel)

theorem x96_vanishes : (tab.x96.full K N tab).Vanishes bad value :=
  x96_ok.vanishes tab_ready (by decide +kernel)

theorem x97_vanishes : (tab.x97.full K N tab).Vanishes bad value :=
  x97_ok.vanishes tab_ready (by decide +kernel)

theorem x98_vanishes : (tab.x98.full K N tab).Vanishes bad value :=
  x98_ok.vanishes tab_ready (by decide +kernel)

theorem x99_vanishes : (tab.x99.full K N tab).Vanishes bad value :=
  x99_ok.vanishes tab_ready (by decide +kernel)

theorem x100_vanishes : (tab.x100.full K N tab).Vanishes bad value :=
  x100_ok.vanishes tab_ready (by decide +kernel)

theorem x101_vanishes : (tab.x101.full K N tab).Vanishes bad value :=
  x101_ok.vanishes tab_ready (by decide +kernel)

theorem x102_vanishes : (tab.x102.full K N tab).Vanishes bad value :=
  x102_ok.vanishes tab_ready (by decide +kernel)

theorem x103_vanishes : (tab.x103.full K N tab).Vanishes bad value :=
  x103_ok.vanishes tab_ready (by decide +kernel)

theorem x104_vanishes : (tab.x104.full K N tab).Vanishes bad value :=
  x104_ok.vanishes tab_ready (by decide +kernel)

theorem x105_vanishes : (tab.x105.full K N tab).Vanishes bad value :=
  x105_ok.vanishes tab_ready (by decide +kernel)

theorem x106_vanishes : (tab.x106.full K N tab).Vanishes bad value :=
  x106_ok.vanishes tab_ready (by decide +kernel)

theorem x107_vanishes : (tab.x107.full K N tab).Vanishes bad value :=
  x107_ok.vanishes tab_ready (by decide +kernel)

theorem x108_vanishes : (tab.x108.full K N tab).Vanishes bad value :=
  x108_ok.vanishes tab_ready (by decide +kernel)

theorem x109_vanishes : (tab.x109.full K N tab).Vanishes bad value :=
  x109_ok.vanishes tab_ready (by decide +kernel)

theorem x110_vanishes : (tab.x110.full K N tab).Vanishes bad value :=
  x110_ok.vanishes tab_ready (by decide +kernel)

theorem x111_vanishes : (tab.x111.full K N tab).Vanishes bad value :=
  x111_ok.vanishes tab_ready (by decide +kernel)

theorem x112_vanishes : (tab.x112.full K N tab).Vanishes bad value :=
  x112_ok.vanishes tab_ready (by decide +kernel)

theorem x113_vanishes : (tab.x113.full K N tab).Vanishes bad value :=
  x113_ok.vanishes tab_ready (by decide +kernel)

theorem x114_vanishes : (tab.x114.full K N tab).Vanishes bad value :=
  x114_ok.vanishes tab_ready (by decide +kernel)

theorem x115_vanishes : (tab.x115.full K N tab).Vanishes bad value :=
  x115_ok.vanishes tab_ready (by decide +kernel)

theorem x116_vanishes : (tab.x116.full K N tab).Vanishes bad value :=
  x116_ok.vanishes tab_ready (by decide +kernel)

theorem x117_vanishes : (tab.x117.full K N tab).Vanishes bad value :=
  x117_ok.vanishes tab_ready (by decide +kernel)

theorem x118_vanishes : (tab.x118.full K N tab).Vanishes bad value :=
  x118_ok.vanishes tab_ready (by decide +kernel)

theorem x119_vanishes : (tab.x119.full K N tab).Vanishes bad value :=
  x119_ok.vanishes tab_ready (by decide +kernel)

theorem x120_vanishes : (tab.x120.full K N tab).Vanishes bad value :=
  x120_ok.vanishes tab_ready (by decide +kernel)

theorem x121_vanishes : (tab.x121.full K N tab).Vanishes bad value :=
  x121_ok.vanishes tab_ready (by decide +kernel)

theorem x122_vanishes : (tab.x122.full K N tab).Vanishes bad value :=
  x122_ok.vanishes tab_ready (by decide +kernel)

theorem x123_vanishes : (tab.x123.full K N tab).Vanishes bad value :=
  x123_ok.vanishes tab_ready (by decide +kernel)

theorem x124_vanishes : (tab.x124.full K N tab).Vanishes bad value :=
  x124_ok.vanishes tab_ready (by decide +kernel)

theorem x125_vanishes : (tab.x125.full K N tab).Vanishes bad value :=
  x125_ok.vanishes tab_ready (by decide +kernel)

theorem x126_vanishes : (tab.x126.full K N tab).Vanishes bad value :=
  x126_ok.vanishes tab_ready (by decide +kernel)

theorem x127_vanishes : (tab.x127.full K N tab).Vanishes bad value :=
  x127_ok.vanishes tab_ready (by decide +kernel)

theorem x128_vanishes : (tab.x128.full K N tab).Vanishes bad value :=
  x128_ok.vanishes tab_ready (by decide +kernel)

theorem x129_vanishes : (tab.x129.full K N tab).Vanishes bad value :=
  x129_ok.vanishes tab_ready (by decide +kernel)

theorem x130_vanishes : (tab.x130.full K N tab).Vanishes bad value :=
  x130_ok.vanishes tab_ready (by decide +kernel)

theorem x131_vanishes : (tab.x131.full K N tab).Vanishes bad value :=
  x131_ok.vanishes tab_ready (by decide +kernel)

theorem x132_vanishes : (tab.x132.full K N tab).Vanishes bad value :=
  x132_ok.vanishes tab_ready (by decide +kernel)

theorem x133_vanishes : (tab.x133.full K N tab).Vanishes bad value :=
  x133_ok.vanishes tab_ready (by decide +kernel)

theorem x134_vanishes : (tab.x134.full K N tab).Vanishes bad value :=
  x134_ok.vanishes tab_ready (by decide +kernel)

theorem x135_vanishes : (tab.x135.full K N tab).Vanishes bad value :=
  x135_ok.vanishes tab_ready (by decide +kernel)

theorem x136_vanishes : (tab.x136.full K N tab).Vanishes bad value :=
  x136_ok.vanishes tab_ready (by decide +kernel)

theorem x137_vanishes : (tab.x137.full K N tab).Vanishes bad value :=
  x137_ok.vanishes tab_ready (by decide +kernel)

theorem x138_vanishes : (tab.x138.full K N tab).Vanishes bad value :=
  x138_ok.vanishes tab_ready (by decide +kernel)

theorem x139_vanishes : (tab.x139.full K N tab).Vanishes bad value :=
  x139_ok.vanishes tab_ready (by decide +kernel)

theorem x140_vanishes : (tab.x140.full K N tab).Vanishes bad value :=
  x140_ok.vanishes tab_ready (by decide +kernel)

theorem x141_vanishes : (tab.x141.full K N tab).Vanishes bad value :=
  x141_ok.vanishes tab_ready (by decide +kernel)

theorem x142_vanishes : (tab.x142.full K N tab).Vanishes bad value :=
  x142_ok.vanishes tab_ready (by decide +kernel)

theorem x143_vanishes : (tab.x143.full K N tab).Vanishes bad value :=
  x143_ok.vanishes tab_ready (by decide +kernel)

theorem x144_vanishes : (tab.x144.full K N tab).Vanishes bad value :=
  x144_ok.vanishes tab_ready (by decide +kernel)

theorem x145_vanishes : (tab.x145.full K N tab).Vanishes bad value :=
  x145_ok.vanishes tab_ready (by decide +kernel)

theorem x146_vanishes : (tab.x146.full K N tab).Vanishes bad value :=
  x146_ok.vanishes tab_ready (by decide +kernel)

theorem x147_vanishes : (tab.x147.full K N tab).Vanishes bad value :=
  x147_ok.vanishes tab_ready (by decide +kernel)

theorem x148_vanishes : (tab.x148.full K N tab).Vanishes bad value :=
  x148_ok.vanishes tab_ready (by decide +kernel)

theorem x149_vanishes : (tab.x149.full K N tab).Vanishes bad value :=
  x149_ok.vanishes tab_ready (by decide +kernel)

theorem x150_vanishes : (tab.x150.full K N tab).Vanishes bad value :=
  x150_ok.vanishes tab_ready (by decide +kernel)

theorem x151_vanishes : (tab.x151.full K N tab).Vanishes bad value :=
  x151_ok.vanishes tab_ready (by decide +kernel)

theorem x152_vanishes : (tab.x152.full K N tab).Vanishes bad value :=
  x152_ok.vanishes tab_ready (by decide +kernel)

theorem x153_vanishes : (tab.x153.full K N tab).Vanishes bad value :=
  x153_ok.vanishes tab_ready (by decide +kernel)

theorem x154_vanishes : (tab.x154.full K N tab).Vanishes bad value :=
  x154_ok.vanishes tab_ready (by decide +kernel)

theorem x155_vanishes : (tab.x155.full K N tab).Vanishes bad value :=
  x155_ok.vanishes tab_ready (by decide +kernel)

theorem x156_vanishes : (tab.x156.full K N tab).Vanishes bad value :=
  x156_ok.vanishes tab_ready (by decide +kernel)

theorem x157_vanishes : (tab.x157.full K N tab).Vanishes bad value :=
  x157_ok.vanishes tab_ready (by decide +kernel)

theorem x158_vanishes : (tab.x158.full K N tab).Vanishes bad value :=
  x158_ok.vanishes tab_ready (by decide +kernel)

theorem x159_vanishes : (tab.x159.full K N tab).Vanishes bad value :=
  x159_ok.vanishes tab_ready (by decide +kernel)

theorem x160_vanishes : (tab.x160.full K N tab).Vanishes bad value :=
  x160_ok.vanishes tab_ready (by decide +kernel)

theorem x161_vanishes : (tab.x161.full K N tab).Vanishes bad value :=
  x161_ok.vanishes tab_ready (by decide +kernel)

theorem x162_vanishes : (tab.x162.full K N tab).Vanishes bad value :=
  x162_ok.vanishes tab_ready (by decide +kernel)

theorem x163_vanishes : (tab.x163.full K N tab).Vanishes bad value :=
  x163_ok.vanishes tab_ready (by decide +kernel)

theorem x164_vanishes : (tab.x164.full K N tab).Vanishes bad value :=
  x164_ok.vanishes tab_ready (by decide +kernel)

theorem x165_vanishes : (tab.x165.full K N tab).Vanishes bad value :=
  x165_ok.vanishes tab_ready (by decide +kernel)

theorem x166_vanishes : (tab.x166.full K N tab).Vanishes bad value :=
  x166_ok.vanishes tab_ready (by decide +kernel)

theorem x167_vanishes : (tab.x167.full K N tab).Vanishes bad value :=
  x167_ok.vanishes tab_ready (by decide +kernel)

theorem x168_vanishes : (tab.x168.full K N tab).Vanishes bad value :=
  x168_ok.vanishes tab_ready (by decide +kernel)

theorem x169_vanishes : (tab.x169.full K N tab).Vanishes bad value :=
  x169_ok.vanishes tab_ready (by decide +kernel)

theorem x170_vanishes : (tab.x170.full K N tab).Vanishes bad value :=
  x170_ok.vanishes tab_ready (by decide +kernel)

theorem x171_vanishes : (tab.x171.full K N tab).Vanishes bad value :=
  x171_ok.vanishes tab_ready (by decide +kernel)

theorem x172_vanishes : (tab.x172.full K N tab).Vanishes bad value :=
  x172_ok.vanishes tab_ready (by decide +kernel)

theorem x173_vanishes : (tab.x173.full K N tab).Vanishes bad value :=
  x173_ok.vanishes tab_ready (by decide +kernel)

theorem x174_vanishes : (tab.x174.full K N tab).Vanishes bad value :=
  x174_ok.vanishes tab_ready (by decide +kernel)

theorem x175_vanishes : (tab.x175.full K N tab).Vanishes bad value :=
  x175_ok.vanishes tab_ready (by decide +kernel)

theorem x176_vanishes : (tab.x176.full K N tab).Vanishes bad value :=
  x176_ok.vanishes tab_ready (by decide +kernel)

theorem x177_vanishes : (tab.x177.full K N tab).Vanishes bad value :=
  x177_ok.vanishes tab_ready (by decide +kernel)

theorem x178_vanishes : (tab.x178.full K N tab).Vanishes bad value :=
  x178_ok.vanishes tab_ready (by decide +kernel)

theorem x179_vanishes : (tab.x179.full K N tab).Vanishes bad value :=
  x179_ok.vanishes tab_ready (by decide +kernel)

theorem x180_vanishes : (tab.x180.full K N tab).Vanishes bad value :=
  x180_ok.vanishes tab_ready (by decide +kernel)

theorem x181_vanishes : (tab.x181.full K N tab).Vanishes bad value :=
  x181_ok.vanishes tab_ready (by decide +kernel)

theorem x182_vanishes : (tab.x182.full K N tab).Vanishes bad value :=
  x182_ok.vanishes tab_ready (by decide +kernel)

theorem x183_vanishes : (tab.x183.full K N tab).Vanishes bad value :=
  x183_ok.vanishes tab_ready (by decide +kernel)

theorem x184_vanishes : (tab.x184.full K N tab).Vanishes bad value :=
  x184_ok.vanishes tab_ready (by decide +kernel)

theorem x185_vanishes : (tab.x185.full K N tab).Vanishes bad value :=
  x185_ok.vanishes tab_ready (by decide +kernel)

theorem x186_vanishes : (tab.x186.full K N tab).Vanishes bad value :=
  x186_ok.vanishes tab_ready (by decide +kernel)

theorem x187_vanishes : (tab.x187.full K N tab).Vanishes bad value :=
  x187_ok.vanishes tab_ready (by decide +kernel)

theorem x188_vanishes : (tab.x188.full K N tab).Vanishes bad value :=
  x188_ok.vanishes tab_ready (by decide +kernel)

theorem x189_vanishes : (tab.x189.full K N tab).Vanishes bad value :=
  x189_ok.vanishes tab_ready (by decide +kernel)

theorem x190_vanishes : (tab.x190.full K N tab).Vanishes bad value :=
  x190_ok.vanishes tab_ready (by decide +kernel)

theorem x191_vanishes : (tab.x191.full K N tab).Vanishes bad value :=
  x191_ok.vanishes tab_ready (by decide +kernel)

theorem x192_vanishes : (tab.x192.full K N tab).Vanishes bad value :=
  x192_ok.vanishes tab_ready (by decide +kernel)

theorem x193_vanishes : (tab.x193.full K N tab).Vanishes bad value :=
  x193_ok.vanishes tab_ready (by decide +kernel)

theorem x194_vanishes : (tab.x194.full K N tab).Vanishes bad value :=
  x194_ok.vanishes tab_ready (by decide +kernel)

theorem x195_vanishes : (tab.x195.full K N tab).Vanishes bad value :=
  x195_ok.vanishes tab_ready (by decide +kernel)

theorem x196_vanishes : (tab.x196.full K N tab).Vanishes bad value :=
  x196_ok.vanishes tab_ready (by decide +kernel)

theorem x197_vanishes : (tab.x197.full K N tab).Vanishes bad value :=
  x197_ok.vanishes tab_ready (by decide +kernel)

theorem x198_vanishes : (tab.x198.full K N tab).Vanishes bad value :=
  x198_ok.vanishes tab_ready (by decide +kernel)

theorem x199_vanishes : (tab.x199.full K N tab).Vanishes bad value :=
  x199_ok.vanishes tab_ready (by decide +kernel)

theorem x200_vanishes : (tab.x200.full K N tab).Vanishes bad value :=
  x200_ok.vanishes tab_ready (by decide +kernel)

theorem x201_vanishes : (tab.x201.full K N tab).Vanishes bad value :=
  x201_ok.vanishes tab_ready (by decide +kernel)

theorem x202_vanishes : (tab.x202.full K N tab).Vanishes bad value :=
  x202_ok.vanishes tab_ready (by decide +kernel)

theorem x203_vanishes : (tab.x203.full K N tab).Vanishes bad value :=
  x203_ok.vanishes tab_ready (by decide +kernel)

theorem x204_vanishes : (tab.x204.full K N tab).Vanishes bad value :=
  x204_ok.vanishes tab_ready (by decide +kernel)

theorem x205_vanishes : (tab.x205.full K N tab).Vanishes bad value :=
  x205_ok.vanishes tab_ready (by decide +kernel)

theorem x206_vanishes : (tab.x206.full K N tab).Vanishes bad value :=
  x206_ok.vanishes tab_ready (by decide +kernel)

theorem x207_vanishes : (tab.x207.full K N tab).Vanishes bad value :=
  x207_ok.vanishes tab_ready (by decide +kernel)

theorem x208_vanishes : (tab.x208.full K N tab).Vanishes bad value :=
  x208_ok.vanishes tab_ready (by decide +kernel)

theorem x209_vanishes : (tab.x209.full K N tab).Vanishes bad value :=
  x209_ok.vanishes tab_ready (by decide +kernel)

theorem x210_vanishes : (tab.x210.full K N tab).Vanishes bad value :=
  x210_ok.vanishes tab_ready (by decide +kernel)

theorem x211_vanishes : (tab.x211.full K N tab).Vanishes bad value :=
  x211_ok.vanishes tab_ready (by decide +kernel)

theorem x212_vanishes : (tab.x212.full K N tab).Vanishes bad value :=
  x212_ok.vanishes tab_ready (by decide +kernel)

theorem x213_vanishes : (tab.x213.full K N tab).Vanishes bad value :=
  x213_ok.vanishes tab_ready (by decide +kernel)

theorem x214_vanishes : (tab.x214.full K N tab).Vanishes bad value :=
  x214_ok.vanishes tab_ready (by decide +kernel)

theorem x215_vanishes : (tab.x215.full K N tab).Vanishes bad value :=
  x215_ok.vanishes tab_ready (by decide +kernel)

theorem x216_vanishes : (tab.x216.full K N tab).Vanishes bad value :=
  x216_ok.vanishes tab_ready (by decide +kernel)

theorem x217_vanishes : (tab.x217.full K N tab).Vanishes bad value :=
  x217_ok.vanishes tab_ready (by decide +kernel)

theorem x218_vanishes : (tab.x218.full K N tab).Vanishes bad value :=
  x218_ok.vanishes tab_ready (by decide +kernel)

theorem x219_vanishes : (tab.x219.full K N tab).Vanishes bad value :=
  x219_ok.vanishes tab_ready (by decide +kernel)

theorem x220_vanishes : (tab.x220.full K N tab).Vanishes bad value :=
  x220_ok.vanishes tab_ready (by decide +kernel)

theorem x221_vanishes : (tab.x221.full K N tab).Vanishes bad value :=
  x221_ok.vanishes tab_ready (by decide +kernel)

theorem x222_vanishes : (tab.x222.full K N tab).Vanishes bad value :=
  x222_ok.vanishes tab_ready (by decide +kernel)

theorem x223_vanishes : (tab.x223.full K N tab).Vanishes bad value :=
  x223_ok.vanishes tab_ready (by decide +kernel)

theorem x224_vanishes : (tab.x224.full K N tab).Vanishes bad value :=
  x224_ok.vanishes tab_ready (by decide +kernel)

theorem x225_vanishes : (tab.x225.full K N tab).Vanishes bad value :=
  x225_ok.vanishes tab_ready (by decide +kernel)

theorem x226_vanishes : (tab.x226.full K N tab).Vanishes bad value :=
  x226_ok.vanishes tab_ready (by decide +kernel)

theorem x227_vanishes : (tab.x227.full K N tab).Vanishes bad value :=
  x227_ok.vanishes tab_ready (by decide +kernel)

theorem x228_vanishes : (tab.x228.full K N tab).Vanishes bad value :=
  x228_ok.vanishes tab_ready (by decide +kernel)

theorem r2709_vanishes : (big.r2709.full K N big).Vanishes bad value :=
  r2709_ok.vanishes big_ready (by decide +kernel)

end QED.FourLoop.LoopB.NumB.System
