/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System3.Ready
public import QED.FourLoop.LoopC.NumC.System3.Rows10
public import QED.FourLoop.LoopC.NumC.System3.Rows11
public import QED.FourLoop.LoopC.NumC.System3.Rows12
public import QED.FourLoop.LoopC.NumC.System3.Rows13
public import QED.FourLoop.LoopC.NumC.System3.Rows14
public import QED.FourLoop.LoopC.NumC.System3.Rows7
public import QED.FourLoop.LoopC.NumC.System3.Rows8
public import QED.FourLoop.LoopC.NumC.System3.Rows9

/-!
# The relations of the certificates at `d = 4`, part 2

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopC.NumC.System3

variable {bad : Finset ℝ}

theorem x51_vanishes :
    (tab.x51.full K N tab).Vanishes bad value :=
  x51_ok.vanishes tab_ready (by decide +kernel)

theorem x52_vanishes :
    (tab.x52.full K N tab).Vanishes bad value :=
  x52_ok.vanishes tab_ready (by decide +kernel)

theorem x53_vanishes :
    (tab.x53.full K N tab).Vanishes bad value :=
  x53_ok.vanishes tab_ready (by decide +kernel)

theorem x54_vanishes :
    (tab.x54.full K N tab).Vanishes bad value :=
  x54_ok.vanishes tab_ready (by decide +kernel)

theorem x55_vanishes :
    (tab.x55.full K N tab).Vanishes bad value :=
  x55_ok.vanishes tab_ready (by decide +kernel)

theorem x56_vanishes :
    (tab.x56.full K N tab).Vanishes bad value :=
  x56_ok.vanishes tab_ready (by decide +kernel)

theorem x58_vanishes :
    (tab.x58.full K N tab).Vanishes bad value :=
  x58_ok.vanishes tab_ready (by decide +kernel)

theorem x62_vanishes :
    (tab.x62.full K N tab).Vanishes bad value :=
  x62_ok.vanishes tab_ready (by decide +kernel)

theorem x64_vanishes :
    (tab.x64.full K N tab).Vanishes bad value :=
  x64_ok.vanishes tab_ready (by decide +kernel)

theorem x65_vanishes :
    (tab.x65.full K N tab).Vanishes bad value :=
  x65_ok.vanishes tab_ready (by decide +kernel)

theorem x66_vanishes :
    (tab.x66.full K N tab).Vanishes bad value :=
  x66_ok.vanishes tab_ready (by decide +kernel)

theorem x67_vanishes :
    (tab.x67.full K N tab).Vanishes bad value :=
  x67_ok.vanishes tab_ready (by decide +kernel)

theorem x68_vanishes :
    (tab.x68.full K N tab).Vanishes bad value :=
  x68_ok.vanishes tab_ready (by decide +kernel)

theorem x70_vanishes :
    (tab.x70.full K N tab).Vanishes bad value :=
  x70_ok.vanishes tab_ready (by decide +kernel)

theorem x72_vanishes :
    (tab.x72.full K N tab).Vanishes bad value :=
  x72_ok.vanishes tab_ready (by decide +kernel)

theorem x76_vanishes :
    (tab.x76.full K N tab).Vanishes bad value :=
  x76_ok.vanishes tab_ready (by decide +kernel)

theorem x77_vanishes :
    (tab.x77.full K N tab).Vanishes bad value :=
  x77_ok.vanishes tab_ready (by decide +kernel)

theorem x80_vanishes :
    (tab.x80.full K N tab).Vanishes bad value :=
  x80_ok.vanishes tab_ready (by decide +kernel)

theorem x83_vanishes :
    (tab.x83.full K N tab).Vanishes bad value :=
  x83_ok.vanishes tab_ready (by decide +kernel)

theorem x84_vanishes :
    (tab.x84.full K N tab).Vanishes bad value :=
  x84_ok.vanishes tab_ready (by decide +kernel)

theorem x85_vanishes :
    (tab.x85.full K N tab).Vanishes bad value :=
  x85_ok.vanishes tab_ready (by decide +kernel)

theorem x86_vanishes :
    (tab.x86.full K N tab).Vanishes bad value :=
  x86_ok.vanishes tab_ready (by decide +kernel)

theorem x87_vanishes :
    (tab.x87.full K N tab).Vanishes bad value :=
  x87_ok.vanishes tab_ready (by decide +kernel)

theorem x88_vanishes :
    (tab.x88.full K N tab).Vanishes bad value :=
  x88_ok.vanishes tab_ready (by decide +kernel)

theorem x89_vanishes :
    (tab.x89.full K N tab).Vanishes bad value :=
  x89_ok.vanishes tab_ready (by decide +kernel)

theorem x90_vanishes :
    (tab.x90.full K N tab).Vanishes bad value :=
  x90_ok.vanishes tab_ready (by decide +kernel)

theorem x91_vanishes :
    (tab.x91.full K N tab).Vanishes bad value :=
  x91_ok.vanishes tab_ready (by decide +kernel)

theorem x92_vanishes :
    (tab.x92.full K N tab).Vanishes bad value :=
  x92_ok.vanishes tab_ready (by decide +kernel)

theorem x93_vanishes :
    (tab.x93.full K N tab).Vanishes bad value :=
  x93_ok.vanishes tab_ready (by decide +kernel)

theorem x94_vanishes :
    (tab.x94.full K N tab).Vanishes bad value :=
  x94_ok.vanishes tab_ready (by decide +kernel)

theorem x95_vanishes :
    (tab.x95.full K N tab).Vanishes bad value :=
  x95_ok.vanishes tab_ready (by decide +kernel)

theorem x96_vanishes :
    (tab.x96.full K N tab).Vanishes bad value :=
  x96_ok.vanishes tab_ready (by decide +kernel)

theorem x97_vanishes :
    (tab.x97.full K N tab).Vanishes bad value :=
  x97_ok.vanishes tab_ready (by decide +kernel)

theorem x98_vanishes :
    (tab.x98.full K N tab).Vanishes bad value :=
  x98_ok.vanishes tab_ready (by decide +kernel)

theorem x99_vanishes :
    (tab.x99.full K N tab).Vanishes bad value :=
  x99_ok.vanishes tab_ready (by decide +kernel)

theorem x102_vanishes :
    (tab.x102.full K N tab).Vanishes bad value :=
  x102_ok.vanishes tab_ready (by decide +kernel)

theorem x103_vanishes :
    (tab.x103.full K N tab).Vanishes bad value :=
  x103_ok.vanishes tab_ready (by decide +kernel)

theorem x104_vanishes :
    (tab.x104.full K N tab).Vanishes bad value :=
  x104_ok.vanishes tab_ready (by decide +kernel)

theorem x105_vanishes :
    (tab.x105.full K N tab).Vanishes bad value :=
  x105_ok.vanishes tab_ready (by decide +kernel)

theorem x106_vanishes :
    (tab.x106.full K N tab).Vanishes bad value :=
  x106_ok.vanishes tab_ready (by decide +kernel)

theorem x107_vanishes :
    (tab.x107.full K N tab).Vanishes bad value :=
  x107_ok.vanishes tab_ready (by decide +kernel)

theorem x108_vanishes :
    (tab.x108.full K N tab).Vanishes bad value :=
  x108_ok.vanishes tab_ready (by decide +kernel)

theorem x114_vanishes :
    (tab.x114.full K N tab).Vanishes bad value :=
  x114_ok.vanishes tab_ready (by decide +kernel)

theorem x115_vanishes :
    (tab.x115.full K N tab).Vanishes bad value :=
  x115_ok.vanishes tab_ready (by decide +kernel)

theorem x119_vanishes :
    (tab.x119.full K N tab).Vanishes bad value :=
  x119_ok.vanishes tab_ready (by decide +kernel)

theorem x120_vanishes :
    (tab.x120.full K N tab).Vanishes bad value :=
  x120_ok.vanishes tab_ready (by decide +kernel)

theorem x122_vanishes :
    (tab.x122.full K N tab).Vanishes bad value :=
  x122_ok.vanishes tab_ready (by decide +kernel)

theorem x123_vanishes :
    (tab.x123.full K N tab).Vanishes bad value :=
  x123_ok.vanishes tab_ready (by decide +kernel)

theorem x125_vanishes :
    (tab.x125.full K N tab).Vanishes bad value :=
  x125_ok.vanishes tab_ready (by decide +kernel)

theorem x127_vanishes :
    (tab.x127.full K N tab).Vanishes bad value :=
  x127_ok.vanishes tab_ready (by decide +kernel)

theorem x128_vanishes :
    (tab.x128.full K N tab).Vanishes bad value :=
  x128_ok.vanishes tab_ready (by decide +kernel)

theorem x129_vanishes :
    (tab.x129.full K N tab).Vanishes bad value :=
  x129_ok.vanishes tab_ready (by decide +kernel)

theorem x130_vanishes :
    (tab.x130.full K N tab).Vanishes bad value :=
  x130_ok.vanishes tab_ready (by decide +kernel)

theorem x131_vanishes :
    (tab.x131.full K N tab).Vanishes bad value :=
  x131_ok.vanishes tab_ready (by decide +kernel)

theorem x132_vanishes :
    (tab.x132.full K N tab).Vanishes bad value :=
  x132_ok.vanishes tab_ready (by decide +kernel)

theorem x134_vanishes :
    (tab.x134.full K N tab).Vanishes bad value :=
  x134_ok.vanishes tab_ready (by decide +kernel)

theorem x135_vanishes :
    (tab.x135.full K N tab).Vanishes bad value :=
  x135_ok.vanishes tab_ready (by decide +kernel)

theorem x142_vanishes :
    (tab.x142.full K N tab).Vanishes bad value :=
  x142_ok.vanishes tab_ready (by decide +kernel)

theorem x143_vanishes :
    (tab.x143.full K N tab).Vanishes bad value :=
  x143_ok.vanishes tab_ready (by decide +kernel)

theorem x144_vanishes :
    (tab.x144.full K N tab).Vanishes bad value :=
  x144_ok.vanishes tab_ready (by decide +kernel)

theorem x145_vanishes :
    (tab.x145.full K N tab).Vanishes bad value :=
  x145_ok.vanishes tab_ready (by decide +kernel)

theorem x151_vanishes :
    (tab.x151.full K N tab).Vanishes bad value :=
  x151_ok.vanishes tab_ready (by decide +kernel)

theorem x154_vanishes :
    (tab.x154.full K N tab).Vanishes bad value :=
  x154_ok.vanishes tab_ready (by decide +kernel)

theorem x158_vanishes :
    (tab.x158.full K N tab).Vanishes bad value :=
  x158_ok.vanishes tab_ready (by decide +kernel)

theorem x168_vanishes :
    (tab.x168.full K N tab).Vanishes bad value :=
  x168_ok.vanishes tab_ready (by decide +kernel)

theorem x170_vanishes :
    (tab.x170.full K N tab).Vanishes bad value :=
  x170_ok.vanishes tab_ready (by decide +kernel)

theorem x176_vanishes :
    (tab.x176.full K N tab).Vanishes bad value :=
  x176_ok.vanishes tab_ready (by decide +kernel)

theorem x177_vanishes :
    (tab.x177.full K N tab).Vanishes bad value :=
  x177_ok.vanishes tab_ready (by decide +kernel)

theorem x178_vanishes :
    (tab.x178.full K N tab).Vanishes bad value :=
  x178_ok.vanishes tab_ready (by decide +kernel)

theorem x180_vanishes :
    (tab.x180.full K N tab).Vanishes bad value :=
  x180_ok.vanishes tab_ready (by decide +kernel)

theorem x181_vanishes :
    (tab.x181.full K N tab).Vanishes bad value :=
  x181_ok.vanishes tab_ready (by decide +kernel)

theorem x182_vanishes :
    (tab.x182.full K N tab).Vanishes bad value :=
  x182_ok.vanishes tab_ready (by decide +kernel)

theorem x184_vanishes :
    (tab.x184.full K N tab).Vanishes bad value :=
  x184_ok.vanishes tab_ready (by decide +kernel)

theorem x188_vanishes :
    (tab.x188.full K N tab).Vanishes bad value :=
  x188_ok.vanishes tab_ready (by decide +kernel)

theorem x189_vanishes :
    (tab.x189.full K N tab).Vanishes bad value :=
  x189_ok.vanishes tab_ready (by decide +kernel)

theorem x196_vanishes :
    (tab.x196.full K N tab).Vanishes bad value :=
  x196_ok.vanishes tab_ready (by decide +kernel)

theorem x199_vanishes :
    (tab.x199.full K N tab).Vanishes bad value :=
  x199_ok.vanishes tab_ready (by decide +kernel)

theorem x200_vanishes :
    (tab.x200.full K N tab).Vanishes bad value :=
  x200_ok.vanishes tab_ready (by decide +kernel)

theorem x201_vanishes :
    (tab.x201.full K N tab).Vanishes bad value :=
  x201_ok.vanishes tab_ready (by decide +kernel)

theorem x202_vanishes :
    (tab.x202.full K N tab).Vanishes bad value :=
  x202_ok.vanishes tab_ready (by decide +kernel)

theorem x203_vanishes :
    (tab.x203.full K N tab).Vanishes bad value :=
  x203_ok.vanishes tab_ready (by decide +kernel)

theorem x204_vanishes :
    (tab.x204.full K N tab).Vanishes bad value :=
  x204_ok.vanishes tab_ready (by decide +kernel)

theorem x206_vanishes :
    (tab.x206.full K N tab).Vanishes bad value :=
  x206_ok.vanishes tab_ready (by decide +kernel)

theorem x207_vanishes :
    (tab.x207.full K N tab).Vanishes bad value :=
  x207_ok.vanishes tab_ready (by decide +kernel)

theorem x208_vanishes :
    (tab.x208.full K N tab).Vanishes bad value :=
  x208_ok.vanishes tab_ready (by decide +kernel)

theorem x209_vanishes :
    (tab.x209.full K N tab).Vanishes bad value :=
  x209_ok.vanishes tab_ready (by decide +kernel)

theorem x210_vanishes :
    (tab.x210.full K N tab).Vanishes bad value :=
  x210_ok.vanishes tab_ready (by decide +kernel)

theorem x212_vanishes :
    (tab.x212.full K N tab).Vanishes bad value :=
  x212_ok.vanishes tab_ready (by decide +kernel)

theorem x215_vanishes :
    (tab.x215.full K N tab).Vanishes bad value :=
  x215_ok.vanishes tab_ready (by decide +kernel)

theorem x216_vanishes :
    (tab.x216.full K N tab).Vanishes bad value :=
  x216_ok.vanishes tab_ready (by decide +kernel)

theorem x217_vanishes :
    (tab.x217.full K N tab).Vanishes bad value :=
  x217_ok.vanishes tab_ready (by decide +kernel)

theorem x218_vanishes :
    (tab.x218.full K N tab).Vanishes bad value :=
  x218_ok.vanishes tab_ready (by decide +kernel)

theorem x219_vanishes :
    (tab.x219.full K N tab).Vanishes bad value :=
  x219_ok.vanishes tab_ready (by decide +kernel)

theorem x220_vanishes :
    (tab.x220.full K N tab).Vanishes bad value :=
  x220_ok.vanishes tab_ready (by decide +kernel)

theorem x221_vanishes :
    (tab.x221.full K N tab).Vanishes bad value :=
  x221_ok.vanishes tab_ready (by decide +kernel)

theorem x222_vanishes :
    (tab.x222.full K N tab).Vanishes bad value :=
  x222_ok.vanishes tab_ready (by decide +kernel)

theorem x223_vanishes :
    (tab.x223.full K N tab).Vanishes bad value :=
  x223_ok.vanishes tab_ready (by decide +kernel)

theorem x224_vanishes :
    (tab.x224.full K N tab).Vanishes bad value :=
  x224_ok.vanishes tab_ready (by decide +kernel)

theorem x225_vanishes :
    (tab.x225.full K N tab).Vanishes bad value :=
  x225_ok.vanishes tab_ready (by decide +kernel)

theorem x226_vanishes :
    (tab.x226.full K N tab).Vanishes bad value :=
  x226_ok.vanishes tab_ready (by decide +kernel)

theorem x227_vanishes :
    (tab.x227.full K N tab).Vanishes bad value :=
  x227_ok.vanishes tab_ready (by decide +kernel)

theorem x228_vanishes :
    (tab.x228.full K N tab).Vanishes bad value :=
  x228_ok.vanishes tab_ready (by decide +kernel)

theorem x230_vanishes :
    (tab.x230.full K N tab).Vanishes bad value :=
  x230_ok.vanishes tab_ready (by decide +kernel)

theorem x231_vanishes :
    (tab.x231.full K N tab).Vanishes bad value :=
  x231_ok.vanishes tab_ready (by decide +kernel)

theorem x232_vanishes :
    (tab.x232.full K N tab).Vanishes bad value :=
  x232_ok.vanishes tab_ready (by decide +kernel)

theorem x233_vanishes :
    (tab.x233.full K N tab).Vanishes bad value :=
  x233_ok.vanishes tab_ready (by decide +kernel)

theorem x234_vanishes :
    (tab.x234.full K N tab).Vanishes bad value :=
  x234_ok.vanishes tab_ready (by decide +kernel)

theorem x235_vanishes :
    (tab.x235.full K N tab).Vanishes bad value :=
  x235_ok.vanishes tab_ready (by decide +kernel)

theorem x236_vanishes :
    (tab.x236.full K N tab).Vanishes bad value :=
  x236_ok.vanishes tab_ready (by decide +kernel)

theorem x237_vanishes :
    (tab.x237.full K N tab).Vanishes bad value :=
  x237_ok.vanishes tab_ready (by decide +kernel)

theorem x239_vanishes :
    (tab.x239.full K N tab).Vanishes bad value :=
  x239_ok.vanishes tab_ready (by decide +kernel)

theorem x242_vanishes :
    (tab.x242.full K N tab).Vanishes bad value :=
  x242_ok.vanishes tab_ready (by decide +kernel)

theorem x243_vanishes :
    (tab.x243.full K N tab).Vanishes bad value :=
  x243_ok.vanishes tab_ready (by decide +kernel)

theorem x244_vanishes :
    (tab.x244.full K N tab).Vanishes bad value :=
  x244_ok.vanishes tab_ready (by decide +kernel)

theorem x245_vanishes :
    (tab.x245.full K N tab).Vanishes bad value :=
  x245_ok.vanishes tab_ready (by decide +kernel)

theorem x247_vanishes :
    (tab.x247.full K N tab).Vanishes bad value :=
  x247_ok.vanishes tab_ready (by decide +kernel)

theorem x248_vanishes :
    (tab.x248.full K N tab).Vanishes bad value :=
  x248_ok.vanishes tab_ready (by decide +kernel)

theorem x249_vanishes :
    (tab.x249.full K N tab).Vanishes bad value :=
  x249_ok.vanishes tab_ready (by decide +kernel)

theorem x250_vanishes :
    (tab.x250.full K N tab).Vanishes bad value :=
  x250_ok.vanishes tab_ready (by decide +kernel)

theorem x251_vanishes :
    (tab.x251.full K N tab).Vanishes bad value :=
  x251_ok.vanishes tab_ready (by decide +kernel)

theorem x252_vanishes :
    (tab.x252.full K N tab).Vanishes bad value :=
  x252_ok.vanishes tab_ready (by decide +kernel)

theorem x253_vanishes :
    (tab.x253.full K N tab).Vanishes bad value :=
  x253_ok.vanishes tab_ready (by decide +kernel)

theorem x254_vanishes :
    (tab.x254.full K N tab).Vanishes bad value :=
  x254_ok.vanishes tab_ready (by decide +kernel)

theorem x255_vanishes :
    (tab.x255.full K N tab).Vanishes bad value :=
  x255_ok.vanishes tab_ready (by decide +kernel)

theorem x257_vanishes :
    (tab.x257.full K N tab).Vanishes bad value :=
  x257_ok.vanishes tab_ready (by decide +kernel)

theorem x259_vanishes :
    (tab.x259.full K N tab).Vanishes bad value :=
  x259_ok.vanishes tab_ready (by decide +kernel)

theorem x263_vanishes :
    (tab.x263.full K N tab).Vanishes bad value :=
  x263_ok.vanishes tab_ready (by decide +kernel)

theorem x264_vanishes :
    (tab.x264.full K N tab).Vanishes bad value :=
  x264_ok.vanishes tab_ready (by decide +kernel)

theorem x275_vanishes :
    (tab.x275.full K N tab).Vanishes bad value :=
  x275_ok.vanishes tab_ready (by decide +kernel)

theorem x286_vanishes :
    (tab.x286.full K N tab).Vanishes bad value :=
  x286_ok.vanishes tab_ready (by decide +kernel)

theorem x287_vanishes :
    (tab.x287.full K N tab).Vanishes bad value :=
  x287_ok.vanishes tab_ready (by decide +kernel)

theorem x288_vanishes :
    (tab.x288.full K N tab).Vanishes bad value :=
  x288_ok.vanishes tab_ready (by decide +kernel)

theorem x289_vanishes :
    (tab.x289.full K N tab).Vanishes bad value :=
  x289_ok.vanishes tab_ready (by decide +kernel)

theorem x291_vanishes :
    (tab.x291.full K N tab).Vanishes bad value :=
  x291_ok.vanishes tab_ready (by decide +kernel)

theorem x298_vanishes :
    (tab.x298.full K N tab).Vanishes bad value :=
  x298_ok.vanishes tab_ready (by decide +kernel)

theorem x314_vanishes :
    (tab.x314.full K N tab).Vanishes bad value :=
  x314_ok.vanishes tab_ready (by decide +kernel)

theorem x319_vanishes :
    (tab.x319.full K N tab).Vanishes bad value :=
  x319_ok.vanishes tab_ready (by decide +kernel)

theorem x320_vanishes :
    (tab.x320.full K N tab).Vanishes bad value :=
  x320_ok.vanishes tab_ready (by decide +kernel)

theorem x322_vanishes :
    (tab.x322.full K N tab).Vanishes bad value :=
  x322_ok.vanishes tab_ready (by decide +kernel)

theorem x323_vanishes :
    (tab.x323.full K N tab).Vanishes bad value :=
  x323_ok.vanishes tab_ready (by decide +kernel)

theorem x324_vanishes :
    (tab.x324.full K N tab).Vanishes bad value :=
  x324_ok.vanishes tab_ready (by decide +kernel)

theorem x325_vanishes :
    (tab.x325.full K N tab).Vanishes bad value :=
  x325_ok.vanishes tab_ready (by decide +kernel)

theorem x450_vanishes :
    (tab.x450.full K N tab).Vanishes bad value :=
  x450_ok.vanishes tab_ready (by decide +kernel)

theorem x451_vanishes :
    (tab.x451.full K N tab).Vanishes bad value :=
  x451_ok.vanishes tab_ready (by decide +kernel)

theorem x453_vanishes :
    (tab.x453.full K N tab).Vanishes bad value :=
  x453_ok.vanishes tab_ready (by decide +kernel)

theorem x454_vanishes :
    (tab.x454.full K N tab).Vanishes bad value :=
  x454_ok.vanishes tab_ready (by decide +kernel)

theorem x457_vanishes :
    (tab.x457.full K N tab).Vanishes bad value :=
  x457_ok.vanishes tab_ready (by decide +kernel)

theorem x458_vanishes :
    (tab.x458.full K N tab).Vanishes bad value :=
  x458_ok.vanishes tab_ready (by decide +kernel)

theorem x459_vanishes :
    (tab.x459.full K N tab).Vanishes bad value :=
  x459_ok.vanishes tab_ready (by decide +kernel)

theorem x460_vanishes :
    (tab.x460.full K N tab).Vanishes bad value :=
  x460_ok.vanishes tab_ready (by decide +kernel)

theorem x461_vanishes :
    (tab.x461.full K N tab).Vanishes bad value :=
  x461_ok.vanishes tab_ready (by decide +kernel)

theorem x462_vanishes :
    (tab.x462.full K N tab).Vanishes bad value :=
  x462_ok.vanishes tab_ready (by decide +kernel)

theorem x463_vanishes :
    (tab.x463.full K N tab).Vanishes bad value :=
  x463_ok.vanishes tab_ready (by decide +kernel)

theorem x464_vanishes :
    (tab.x464.full K N tab).Vanishes bad value :=
  x464_ok.vanishes tab_ready (by decide +kernel)

theorem x465_vanishes :
    (tab.x465.full K N tab).Vanishes bad value :=
  x465_ok.vanishes tab_ready (by decide +kernel)

theorem x466_vanishes :
    (tab.x466.full K N tab).Vanishes bad value :=
  x466_ok.vanishes tab_ready (by decide +kernel)

theorem x467_vanishes :
    (tab.x467.full K N tab).Vanishes bad value :=
  x467_ok.vanishes tab_ready (by decide +kernel)

theorem x468_vanishes :
    (tab.x468.full K N tab).Vanishes bad value :=
  x468_ok.vanishes tab_ready (by decide +kernel)

theorem x469_vanishes :
    (tab.x469.full K N tab).Vanishes bad value :=
  x469_ok.vanishes tab_ready (by decide +kernel)

theorem x470_vanishes :
    (tab.x470.full K N tab).Vanishes bad value :=
  x470_ok.vanishes tab_ready (by decide +kernel)

theorem x471_vanishes :
    (tab.x471.full K N tab).Vanishes bad value :=
  x471_ok.vanishes tab_ready (by decide +kernel)

theorem x472_vanishes :
    (tab.x472.full K N tab).Vanishes bad value :=
  x472_ok.vanishes tab_ready (by decide +kernel)

theorem x473_vanishes :
    (tab.x473.full K N tab).Vanishes bad value :=
  x473_ok.vanishes tab_ready (by decide +kernel)

theorem x474_vanishes :
    (tab.x474.full K N tab).Vanishes bad value :=
  x474_ok.vanishes tab_ready (by decide +kernel)

theorem x475_vanishes :
    (tab.x475.full K N tab).Vanishes bad value :=
  x475_ok.vanishes tab_ready (by decide +kernel)

theorem x476_vanishes :
    (tab.x476.full K N tab).Vanishes bad value :=
  x476_ok.vanishes tab_ready (by decide +kernel)

theorem x477_vanishes :
    (tab.x477.full K N tab).Vanishes bad value :=
  x477_ok.vanishes tab_ready (by decide +kernel)

theorem x478_vanishes :
    (tab.x478.full K N tab).Vanishes bad value :=
  x478_ok.vanishes tab_ready (by decide +kernel)

theorem x479_vanishes :
    (tab.x479.full K N tab).Vanishes bad value :=
  x479_ok.vanishes tab_ready (by decide +kernel)

theorem x480_vanishes :
    (tab.x480.full K N tab).Vanishes bad value :=
  x480_ok.vanishes tab_ready (by decide +kernel)

theorem x481_vanishes :
    (tab.x481.full K N tab).Vanishes bad value :=
  x481_ok.vanishes tab_ready (by decide +kernel)

theorem x482_vanishes :
    (tab.x482.full K N tab).Vanishes bad value :=
  x482_ok.vanishes tab_ready (by decide +kernel)

theorem x483_vanishes :
    (tab.x483.full K N tab).Vanishes bad value :=
  x483_ok.vanishes tab_ready (by decide +kernel)

theorem x484_vanishes :
    (tab.x484.full K N tab).Vanishes bad value :=
  x484_ok.vanishes tab_ready (by decide +kernel)

theorem x486_vanishes :
    (tab.x486.full K N tab).Vanishes bad value :=
  x486_ok.vanishes tab_ready (by decide +kernel)

theorem x487_vanishes :
    (tab.x487.full K N tab).Vanishes bad value :=
  x487_ok.vanishes tab_ready (by decide +kernel)

theorem x488_vanishes :
    (tab.x488.full K N tab).Vanishes bad value :=
  x488_ok.vanishes tab_ready (by decide +kernel)

theorem x490_vanishes :
    (tab.x490.full K N tab).Vanishes bad value :=
  x490_ok.vanishes tab_ready (by decide +kernel)

theorem x491_vanishes :
    (tab.x491.full K N tab).Vanishes bad value :=
  x491_ok.vanishes tab_ready (by decide +kernel)

theorem x492_vanishes :
    (tab.x492.full K N tab).Vanishes bad value :=
  x492_ok.vanishes tab_ready (by decide +kernel)

theorem x493_vanishes :
    (tab.x493.full K N tab).Vanishes bad value :=
  x493_ok.vanishes tab_ready (by decide +kernel)

theorem x494_vanishes :
    (tab.x494.full K N tab).Vanishes bad value :=
  x494_ok.vanishes tab_ready (by decide +kernel)

theorem x495_vanishes :
    (tab.x495.full K N tab).Vanishes bad value :=
  x495_ok.vanishes tab_ready (by decide +kernel)

theorem x496_vanishes :
    (tab.x496.full K N tab).Vanishes bad value :=
  x496_ok.vanishes tab_ready (by decide +kernel)

theorem x497_vanishes :
    (tab.x497.full K N tab).Vanishes bad value :=
  x497_ok.vanishes tab_ready (by decide +kernel)

theorem x498_vanishes :
    (tab.x498.full K N tab).Vanishes bad value :=
  x498_ok.vanishes tab_ready (by decide +kernel)

theorem x499_vanishes :
    (tab.x499.full K N tab).Vanishes bad value :=
  x499_ok.vanishes tab_ready (by decide +kernel)

theorem x500_vanishes :
    (tab.x500.full K N tab).Vanishes bad value :=
  x500_ok.vanishes tab_ready (by decide +kernel)

theorem x501_vanishes :
    (tab.x501.full K N tab).Vanishes bad value :=
  x501_ok.vanishes tab_ready (by decide +kernel)

theorem x502_vanishes :
    (tab.x502.full K N tab).Vanishes bad value :=
  x502_ok.vanishes tab_ready (by decide +kernel)

theorem x503_vanishes :
    (tab.x503.full K N tab).Vanishes bad value :=
  x503_ok.vanishes tab_ready (by decide +kernel)

theorem x504_vanishes :
    (tab.x504.full K N tab).Vanishes bad value :=
  x504_ok.vanishes tab_ready (by decide +kernel)

theorem x505_vanishes :
    (tab.x505.full K N tab).Vanishes bad value :=
  x505_ok.vanishes tab_ready (by decide +kernel)

theorem x506_vanishes :
    (tab.x506.full K N tab).Vanishes bad value :=
  x506_ok.vanishes tab_ready (by decide +kernel)

theorem x507_vanishes :
    (tab.x507.full K N tab).Vanishes bad value :=
  x507_ok.vanishes tab_ready (by decide +kernel)

theorem x508_vanishes :
    (tab.x508.full K N tab).Vanishes bad value :=
  x508_ok.vanishes tab_ready (by decide +kernel)

theorem x509_vanishes :
    (tab.x509.full K N tab).Vanishes bad value :=
  x509_ok.vanishes tab_ready (by decide +kernel)

theorem x510_vanishes :
    (tab.x510.full K N tab).Vanishes bad value :=
  x510_ok.vanishes tab_ready (by decide +kernel)

theorem x511_vanishes :
    (tab.x511.full K N tab).Vanishes bad value :=
  x511_ok.vanishes tab_ready (by decide +kernel)

theorem x512_vanishes :
    (tab.x512.full K N tab).Vanishes bad value :=
  x512_ok.vanishes tab_ready (by decide +kernel)

theorem x513_vanishes :
    (tab.x513.full K N tab).Vanishes bad value :=
  x513_ok.vanishes tab_ready (by decide +kernel)

theorem x514_vanishes :
    (tab.x514.full K N tab).Vanishes bad value :=
  x514_ok.vanishes tab_ready (by decide +kernel)

theorem x515_vanishes :
    (tab.x515.full K N tab).Vanishes bad value :=
  x515_ok.vanishes tab_ready (by decide +kernel)

theorem x516_vanishes :
    (tab.x516.full K N tab).Vanishes bad value :=
  x516_ok.vanishes tab_ready (by decide +kernel)

theorem x517_vanishes :
    (tab.x517.full K N tab).Vanishes bad value :=
  x517_ok.vanishes tab_ready (by decide +kernel)

theorem x518_vanishes :
    (tab.x518.full K N tab).Vanishes bad value :=
  x518_ok.vanishes tab_ready (by decide +kernel)

theorem x519_vanishes :
    (tab.x519.full K N tab).Vanishes bad value :=
  x519_ok.vanishes tab_ready (by decide +kernel)

theorem x520_vanishes :
    (tab.x520.full K N tab).Vanishes bad value :=
  x520_ok.vanishes tab_ready (by decide +kernel)

theorem x521_vanishes :
    (tab.x521.full K N tab).Vanishes bad value :=
  x521_ok.vanishes tab_ready (by decide +kernel)

theorem x522_vanishes :
    (tab.x522.full K N tab).Vanishes bad value :=
  x522_ok.vanishes tab_ready (by decide +kernel)

theorem x523_vanishes :
    (tab.x523.full K N tab).Vanishes bad value :=
  x523_ok.vanishes tab_ready (by decide +kernel)

theorem x526_vanishes :
    (tab.x526.full K N tab).Vanishes bad value :=
  x526_ok.vanishes tab_ready (by decide +kernel)

theorem x527_vanishes :
    (tab.x527.full K N tab).Vanishes bad value :=
  x527_ok.vanishes tab_ready (by decide +kernel)

theorem x529_vanishes :
    (tab.x529.full K N tab).Vanishes bad value :=
  x529_ok.vanishes tab_ready (by decide +kernel)

theorem x530_vanishes :
    (tab.x530.full K N tab).Vanishes bad value :=
  x530_ok.vanishes tab_ready (by decide +kernel)

theorem x531_vanishes :
    (tab.x531.full K N tab).Vanishes bad value :=
  x531_ok.vanishes tab_ready (by decide +kernel)

theorem x532_vanishes :
    (tab.x532.full K N tab).Vanishes bad value :=
  x532_ok.vanishes tab_ready (by decide +kernel)

theorem x533_vanishes :
    (tab.x533.full K N tab).Vanishes bad value :=
  x533_ok.vanishes tab_ready (by decide +kernel)

theorem x535_vanishes :
    (tab.x535.full K N tab).Vanishes bad value :=
  x535_ok.vanishes tab_ready (by decide +kernel)

theorem x536_vanishes :
    (tab.x536.full K N tab).Vanishes bad value :=
  x536_ok.vanishes tab_ready (by decide +kernel)

theorem x537_vanishes :
    (tab.x537.full K N tab).Vanishes bad value :=
  x537_ok.vanishes tab_ready (by decide +kernel)

theorem x538_vanishes :
    (tab.x538.full K N tab).Vanishes bad value :=
  x538_ok.vanishes tab_ready (by decide +kernel)

theorem x539_vanishes :
    (tab.x539.full K N tab).Vanishes bad value :=
  x539_ok.vanishes tab_ready (by decide +kernel)

theorem x542_vanishes :
    (tab.x542.full K N tab).Vanishes bad value :=
  x542_ok.vanishes tab_ready (by decide +kernel)

theorem x543_vanishes :
    (tab.x543.full K N tab).Vanishes bad value :=
  x543_ok.vanishes tab_ready (by decide +kernel)

theorem x544_vanishes :
    (tab.x544.full K N tab).Vanishes bad value :=
  x544_ok.vanishes tab_ready (by decide +kernel)

theorem x545_vanishes :
    (tab.x545.full K N tab).Vanishes bad value :=
  x545_ok.vanishes tab_ready (by decide +kernel)

theorem x546_vanishes :
    (tab.x546.full K N tab).Vanishes bad value :=
  x546_ok.vanishes tab_ready (by decide +kernel)

theorem x547_vanishes :
    (tab.x547.full K N tab).Vanishes bad value :=
  x547_ok.vanishes tab_ready (by decide +kernel)

theorem x548_vanishes :
    (tab.x548.full K N tab).Vanishes bad value :=
  x548_ok.vanishes tab_ready (by decide +kernel)

theorem x549_vanishes :
    (tab.x549.full K N tab).Vanishes bad value :=
  x549_ok.vanishes tab_ready (by decide +kernel)

theorem x550_vanishes :
    (tab.x550.full K N tab).Vanishes bad value :=
  x550_ok.vanishes tab_ready (by decide +kernel)

theorem x551_vanishes :
    (tab.x551.full K N tab).Vanishes bad value :=
  x551_ok.vanishes tab_ready (by decide +kernel)

theorem x552_vanishes :
    (tab.x552.full K N tab).Vanishes bad value :=
  x552_ok.vanishes tab_ready (by decide +kernel)

theorem x553_vanishes :
    (tab.x553.full K N tab).Vanishes bad value :=
  x553_ok.vanishes tab_ready (by decide +kernel)

theorem x554_vanishes :
    (tab.x554.full K N tab).Vanishes bad value :=
  x554_ok.vanishes tab_ready (by decide +kernel)

theorem x555_vanishes :
    (tab.x555.full K N tab).Vanishes bad value :=
  x555_ok.vanishes tab_ready (by decide +kernel)

theorem x556_vanishes :
    (tab.x556.full K N tab).Vanishes bad value :=
  x556_ok.vanishes tab_ready (by decide +kernel)

theorem x557_vanishes :
    (tab.x557.full K N tab).Vanishes bad value :=
  x557_ok.vanishes tab_ready (by decide +kernel)

theorem x558_vanishes :
    (tab.x558.full K N tab).Vanishes bad value :=
  x558_ok.vanishes tab_ready (by decide +kernel)

theorem x559_vanishes :
    (tab.x559.full K N tab).Vanishes bad value :=
  x559_ok.vanishes tab_ready (by decide +kernel)

theorem x560_vanishes :
    (tab.x560.full K N tab).Vanishes bad value :=
  x560_ok.vanishes tab_ready (by decide +kernel)

theorem x561_vanishes :
    (tab.x561.full K N tab).Vanishes bad value :=
  x561_ok.vanishes tab_ready (by decide +kernel)

theorem x562_vanishes :
    (tab.x562.full K N tab).Vanishes bad value :=
  x562_ok.vanishes tab_ready (by decide +kernel)

theorem x563_vanishes :
    (tab.x563.full K N tab).Vanishes bad value :=
  x563_ok.vanishes tab_ready (by decide +kernel)

theorem x564_vanishes :
    (tab.x564.full K N tab).Vanishes bad value :=
  x564_ok.vanishes tab_ready (by decide +kernel)

theorem x565_vanishes :
    (tab.x565.full K N tab).Vanishes bad value :=
  x565_ok.vanishes tab_ready (by decide +kernel)

theorem x566_vanishes :
    (tab.x566.full K N tab).Vanishes bad value :=
  x566_ok.vanishes tab_ready (by decide +kernel)

theorem x567_vanishes :
    (tab.x567.full K N tab).Vanishes bad value :=
  x567_ok.vanishes tab_ready (by decide +kernel)

theorem x568_vanishes :
    (tab.x568.full K N tab).Vanishes bad value :=
  x568_ok.vanishes tab_ready (by decide +kernel)

end QED.FourLoop.LoopC.NumC.System3
