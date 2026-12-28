/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System.Ready
public import QED.FourLoop.LoopC.NumC.System.Rows0
public import QED.FourLoop.LoopC.NumC.System.Rows1
public import QED.FourLoop.LoopC.NumC.System.Rows2

/-!
# The relations of the certificates at `d = 4`, part 0

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopC.NumC.System

variable {bad : Finset ℝ}

theorem d0_vanishes :
    (tab.d0.full K N tab).Vanishes bad value :=
  d0_ok.vanishes tab_ready (by decide +kernel)

theorem d1_vanishes :
    (tab.d1.full K N tab).Vanishes bad value :=
  d1_ok.vanishes tab_ready (by decide +kernel)

theorem d2_vanishes :
    (tab.d2.full K N tab).Vanishes bad value :=
  d2_ok.vanishes tab_ready (by decide +kernel)

theorem d3_vanishes :
    (tab.d3.full K N tab).Vanishes bad value :=
  d3_ok.vanishes tab_ready (by decide +kernel)

theorem d4_vanishes :
    (tab.d4.full K N tab).Vanishes bad value :=
  d4_ok.vanishes tab_ready (by decide +kernel)

theorem d5_vanishes :
    (tab.d5.full K N tab).Vanishes bad value :=
  d5_ok.vanishes tab_ready (by decide +kernel)

theorem d6_vanishes :
    (tab.d6.full K N tab).Vanishes bad value :=
  d6_ok.vanishes tab_ready (by decide +kernel)

theorem d7_vanishes :
    (tab.d7.full K N tab).Vanishes bad value :=
  d7_ok.vanishes tab_ready (by decide +kernel)

theorem d8_vanishes :
    (tab.d8.full K N tab).Vanishes bad value :=
  d8_ok.vanishes tab_ready (by decide +kernel)

theorem d9_vanishes :
    (tab.d9.full K N tab).Vanishes bad value :=
  d9_ok.vanishes tab_ready (by decide +kernel)

theorem d10_vanishes :
    (tab.d10.full K N tab).Vanishes bad value :=
  d10_ok.vanishes tab_ready (by decide +kernel)

theorem d11_vanishes :
    (tab.d11.full K N tab).Vanishes bad value :=
  d11_ok.vanishes tab_ready (by decide +kernel)

theorem d12_vanishes :
    (tab.d12.full K N tab).Vanishes bad value :=
  d12_ok.vanishes tab_ready (by decide +kernel)

theorem d13_vanishes :
    (tab.d13.full K N tab).Vanishes bad value :=
  d13_ok.vanishes tab_ready (by decide +kernel)

theorem d14_vanishes :
    (tab.d14.full K N tab).Vanishes bad value :=
  d14_ok.vanishes tab_ready (by decide +kernel)

theorem d15_vanishes :
    (tab.d15.full K N tab).Vanishes bad value :=
  d15_ok.vanishes tab_ready (by decide +kernel)

theorem d16_vanishes :
    (tab.d16.full K N tab).Vanishes bad value :=
  d16_ok.vanishes tab_ready (by decide +kernel)

theorem d17_vanishes :
    (tab.d17.full K N tab).Vanishes bad value :=
  d17_ok.vanishes tab_ready (by decide +kernel)

theorem d18_vanishes :
    (tab.d18.full K N tab).Vanishes bad value :=
  d18_ok.vanishes tab_ready (by decide +kernel)

theorem d19_vanishes :
    (tab.d19.full K N tab).Vanishes bad value :=
  d19_ok.vanishes tab_ready (by decide +kernel)

theorem d20_vanishes :
    (tab.d20.full K N tab).Vanishes bad value :=
  d20_ok.vanishes tab_ready (by decide +kernel)

theorem d21_vanishes :
    (tab.d21.full K N tab).Vanishes bad value :=
  d21_ok.vanishes tab_ready (by decide +kernel)

theorem d22_vanishes :
    (tab.d22.full K N tab).Vanishes bad value :=
  d22_ok.vanishes tab_ready (by decide +kernel)

theorem d23_vanishes :
    (tab.d23.full K N tab).Vanishes bad value :=
  d23_ok.vanishes tab_ready (by decide +kernel)

theorem d24_vanishes :
    (tab.d24.full K N tab).Vanishes bad value :=
  d24_ok.vanishes tab_ready (by decide +kernel)

theorem d25_vanishes :
    (tab.d25.full K N tab).Vanishes bad value :=
  d25_ok.vanishes tab_ready (by decide +kernel)

theorem d26_vanishes :
    (tab.d26.full K N tab).Vanishes bad value :=
  d26_ok.vanishes tab_ready (by decide +kernel)

theorem d27_vanishes :
    (tab.d27.full K N tab).Vanishes bad value :=
  d27_ok.vanishes tab_ready (by decide +kernel)

theorem d28_vanishes :
    (tab.d28.full K N tab).Vanishes bad value :=
  d28_ok.vanishes tab_ready (by decide +kernel)

theorem d29_vanishes :
    (tab.d29.full K N tab).Vanishes bad value :=
  d29_ok.vanishes tab_ready (by decide +kernel)

theorem d30_vanishes :
    (tab.d30.full K N tab).Vanishes bad value :=
  d30_ok.vanishes tab_ready (by decide +kernel)

theorem d31_vanishes :
    (tab.d31.full K N tab).Vanishes bad value :=
  d31_ok.vanishes tab_ready (by decide +kernel)

theorem d32_vanishes :
    (tab.d32.full K N tab).Vanishes bad value :=
  d32_ok.vanishes tab_ready (by decide +kernel)

theorem d33_vanishes :
    (tab.d33.full K N tab).Vanishes bad value :=
  d33_ok.vanishes tab_ready (by decide +kernel)

theorem d34_vanishes :
    (tab.d34.full K N tab).Vanishes bad value :=
  d34_ok.vanishes tab_ready (by decide +kernel)

theorem d35_vanishes :
    (tab.d35.full K N tab).Vanishes bad value :=
  d35_ok.vanishes tab_ready (by decide +kernel)

theorem d36_vanishes :
    (tab.d36.full K N tab).Vanishes bad value :=
  d36_ok.vanishes tab_ready (by decide +kernel)

theorem d37_vanishes :
    (tab.d37.full K N tab).Vanishes bad value :=
  d37_ok.vanishes tab_ready (by decide +kernel)

theorem d38_vanishes :
    (tab.d38.full K N tab).Vanishes bad value :=
  d38_ok.vanishes tab_ready (by decide +kernel)

theorem d39_vanishes :
    (tab.d39.full K N tab).Vanishes bad value :=
  d39_ok.vanishes tab_ready (by decide +kernel)

theorem d40_vanishes :
    (tab.d40.full K N tab).Vanishes bad value :=
  d40_ok.vanishes tab_ready (by decide +kernel)

theorem d41_vanishes :
    (tab.d41.full K N tab).Vanishes bad value :=
  d41_ok.vanishes tab_ready (by decide +kernel)

theorem d42_vanishes :
    (tab.d42.full K N tab).Vanishes bad value :=
  d42_ok.vanishes tab_ready (by decide +kernel)

theorem d43_vanishes :
    (tab.d43.full K N tab).Vanishes bad value :=
  d43_ok.vanishes tab_ready (by decide +kernel)

theorem d44_vanishes :
    (tab.d44.full K N tab).Vanishes bad value :=
  d44_ok.vanishes tab_ready (by decide +kernel)

theorem d45_vanishes :
    (tab.d45.full K N tab).Vanishes bad value :=
  d45_ok.vanishes tab_ready (by decide +kernel)

theorem d46_vanishes :
    (tab.d46.full K N tab).Vanishes bad value :=
  d46_ok.vanishes tab_ready (by decide +kernel)

theorem d47_vanishes :
    (tab.d47.full K N tab).Vanishes bad value :=
  d47_ok.vanishes tab_ready (by decide +kernel)

theorem d48_vanishes :
    (tab.d48.full K N tab).Vanishes bad value :=
  d48_ok.vanishes tab_ready (by decide +kernel)

theorem d49_vanishes :
    (tab.d49.full K N tab).Vanishes bad value :=
  d49_ok.vanishes tab_ready (by decide +kernel)

theorem d50_vanishes :
    (tab.d50.full K N tab).Vanishes bad value :=
  d50_ok.vanishes tab_ready (by decide +kernel)

theorem d51_vanishes :
    (tab.d51.full K N tab).Vanishes bad value :=
  d51_ok.vanishes tab_ready (by decide +kernel)

theorem d52_vanishes :
    (tab.d52.full K N tab).Vanishes bad value :=
  d52_ok.vanishes tab_ready (by decide +kernel)

theorem d53_vanishes :
    (tab.d53.full K N tab).Vanishes bad value :=
  d53_ok.vanishes tab_ready (by decide +kernel)

theorem d54_vanishes :
    (tab.d54.full K N tab).Vanishes bad value :=
  d54_ok.vanishes tab_ready (by decide +kernel)

theorem d55_vanishes :
    (tab.d55.full K N tab).Vanishes bad value :=
  d55_ok.vanishes tab_ready (by decide +kernel)

theorem d56_vanishes :
    (tab.d56.full K N tab).Vanishes bad value :=
  d56_ok.vanishes tab_ready (by decide +kernel)

theorem d57_vanishes :
    (tab.d57.full K N tab).Vanishes bad value :=
  d57_ok.vanishes tab_ready (by decide +kernel)

theorem d58_vanishes :
    (tab.d58.full K N tab).Vanishes bad value :=
  d58_ok.vanishes tab_ready (by decide +kernel)

theorem d59_vanishes :
    (tab.d59.full K N tab).Vanishes bad value :=
  d59_ok.vanishes tab_ready (by decide +kernel)

theorem d61_vanishes :
    (tab.d61.full K N tab).Vanishes bad value :=
  d61_ok.vanishes tab_ready (by decide +kernel)

theorem d62_vanishes :
    (tab.d62.full K N tab).Vanishes bad value :=
  d62_ok.vanishes tab_ready (by decide +kernel)

theorem d63_vanishes :
    (tab.d63.full K N tab).Vanishes bad value :=
  d63_ok.vanishes tab_ready (by decide +kernel)

theorem d64_vanishes :
    (tab.d64.full K N tab).Vanishes bad value :=
  d64_ok.vanishes tab_ready (by decide +kernel)

theorem d65_vanishes :
    (tab.d65.full K N tab).Vanishes bad value :=
  d65_ok.vanishes tab_ready (by decide +kernel)

theorem d66_vanishes :
    (tab.d66.full K N tab).Vanishes bad value :=
  d66_ok.vanishes tab_ready (by decide +kernel)

theorem d67_vanishes :
    (tab.d67.full K N tab).Vanishes bad value :=
  d67_ok.vanishes tab_ready (by decide +kernel)

theorem d68_vanishes :
    (tab.d68.full K N tab).Vanishes bad value :=
  d68_ok.vanishes tab_ready (by decide +kernel)

theorem d69_vanishes :
    (tab.d69.full K N tab).Vanishes bad value :=
  d69_ok.vanishes tab_ready (by decide +kernel)

theorem d70_vanishes :
    (tab.d70.full K N tab).Vanishes bad value :=
  d70_ok.vanishes tab_ready (by decide +kernel)

theorem d72_vanishes :
    (tab.d72.full K N tab).Vanishes bad value :=
  d72_ok.vanishes tab_ready (by decide +kernel)

theorem d73_vanishes :
    (tab.d73.full K N tab).Vanishes bad value :=
  d73_ok.vanishes tab_ready (by decide +kernel)

theorem d74_vanishes :
    (tab.d74.full K N tab).Vanishes bad value :=
  d74_ok.vanishes tab_ready (by decide +kernel)

theorem d75_vanishes :
    (tab.d75.full K N tab).Vanishes bad value :=
  d75_ok.vanishes tab_ready (by decide +kernel)

theorem d76_vanishes :
    (tab.d76.full K N tab).Vanishes bad value :=
  d76_ok.vanishes tab_ready (by decide +kernel)

theorem d77_vanishes :
    (tab.d77.full K N tab).Vanishes bad value :=
  d77_ok.vanishes tab_ready (by decide +kernel)

theorem d78_vanishes :
    (tab.d78.full K N tab).Vanishes bad value :=
  d78_ok.vanishes tab_ready (by decide +kernel)

theorem d79_vanishes :
    (tab.d79.full K N tab).Vanishes bad value :=
  d79_ok.vanishes tab_ready (by decide +kernel)

theorem d80_vanishes :
    (tab.d80.full K N tab).Vanishes bad value :=
  d80_ok.vanishes tab_ready (by decide +kernel)

theorem d81_vanishes :
    (tab.d81.full K N tab).Vanishes bad value :=
  d81_ok.vanishes tab_ready (by decide +kernel)

theorem d82_vanishes :
    (tab.d82.full K N tab).Vanishes bad value :=
  d82_ok.vanishes tab_ready (by decide +kernel)

theorem d83_vanishes :
    (tab.d83.full K N tab).Vanishes bad value :=
  d83_ok.vanishes tab_ready (by decide +kernel)

theorem d84_vanishes :
    (tab.d84.full K N tab).Vanishes bad value :=
  d84_ok.vanishes tab_ready (by decide +kernel)

theorem d85_vanishes :
    (tab.d85.full K N tab).Vanishes bad value :=
  d85_ok.vanishes tab_ready (by decide +kernel)

theorem d86_vanishes :
    (tab.d86.full K N tab).Vanishes bad value :=
  d86_ok.vanishes tab_ready (by decide +kernel)

theorem d87_vanishes :
    (tab.d87.full K N tab).Vanishes bad value :=
  d87_ok.vanishes tab_ready (by decide +kernel)

theorem d88_vanishes :
    (tab.d88.full K N tab).Vanishes bad value :=
  d88_ok.vanishes tab_ready (by decide +kernel)

theorem d89_vanishes :
    (tab.d89.full K N tab).Vanishes bad value :=
  d89_ok.vanishes tab_ready (by decide +kernel)

theorem d90_vanishes :
    (tab.d90.full K N tab).Vanishes bad value :=
  d90_ok.vanishes tab_ready (by decide +kernel)

theorem d91_vanishes :
    (tab.d91.full K N tab).Vanishes bad value :=
  d91_ok.vanishes tab_ready (by decide +kernel)

theorem d92_vanishes :
    (tab.d92.full K N tab).Vanishes bad value :=
  d92_ok.vanishes tab_ready (by decide +kernel)

theorem d94_vanishes :
    (tab.d94.full K N tab).Vanishes bad value :=
  d94_ok.vanishes tab_ready (by decide +kernel)

theorem d95_vanishes :
    (tab.d95.full K N tab).Vanishes bad value :=
  d95_ok.vanishes tab_ready (by decide +kernel)

theorem d96_vanishes :
    (tab.d96.full K N tab).Vanishes bad value :=
  d96_ok.vanishes tab_ready (by decide +kernel)

theorem d97_vanishes :
    (tab.d97.full K N tab).Vanishes bad value :=
  d97_ok.vanishes tab_ready (by decide +kernel)

theorem d98_vanishes :
    (tab.d98.full K N tab).Vanishes bad value :=
  d98_ok.vanishes tab_ready (by decide +kernel)

theorem d99_vanishes :
    (tab.d99.full K N tab).Vanishes bad value :=
  d99_ok.vanishes tab_ready (by decide +kernel)

theorem d100_vanishes :
    (tab.d100.full K N tab).Vanishes bad value :=
  d100_ok.vanishes tab_ready (by decide +kernel)

theorem d101_vanishes :
    (tab.d101.full K N tab).Vanishes bad value :=
  d101_ok.vanishes tab_ready (by decide +kernel)

theorem d102_vanishes :
    (tab.d102.full K N tab).Vanishes bad value :=
  d102_ok.vanishes tab_ready (by decide +kernel)

theorem d103_vanishes :
    (tab.d103.full K N tab).Vanishes bad value :=
  d103_ok.vanishes tab_ready (by decide +kernel)

theorem d104_vanishes :
    (tab.d104.full K N tab).Vanishes bad value :=
  d104_ok.vanishes tab_ready (by decide +kernel)

theorem d105_vanishes :
    (tab.d105.full K N tab).Vanishes bad value :=
  d105_ok.vanishes tab_ready (by decide +kernel)

theorem d106_vanishes :
    (tab.d106.full K N tab).Vanishes bad value :=
  d106_ok.vanishes tab_ready (by decide +kernel)

theorem d107_vanishes :
    (tab.d107.full K N tab).Vanishes bad value :=
  d107_ok.vanishes tab_ready (by decide +kernel)

theorem d108_vanishes :
    (tab.d108.full K N tab).Vanishes bad value :=
  d108_ok.vanishes tab_ready (by decide +kernel)

theorem d109_vanishes :
    (tab.d109.full K N tab).Vanishes bad value :=
  d109_ok.vanishes tab_ready (by decide +kernel)

theorem d110_vanishes :
    (tab.d110.full K N tab).Vanishes bad value :=
  d110_ok.vanishes tab_ready (by decide +kernel)

theorem d111_vanishes :
    (tab.d111.full K N tab).Vanishes bad value :=
  d111_ok.vanishes tab_ready (by decide +kernel)

theorem d112_vanishes :
    (tab.d112.full K N tab).Vanishes bad value :=
  d112_ok.vanishes tab_ready (by decide +kernel)

theorem d113_vanishes :
    (tab.d113.full K N tab).Vanishes bad value :=
  d113_ok.vanishes tab_ready (by decide +kernel)

theorem d114_vanishes :
    (tab.d114.full K N tab).Vanishes bad value :=
  d114_ok.vanishes tab_ready (by decide +kernel)

theorem d115_vanishes :
    (tab.d115.full K N tab).Vanishes bad value :=
  d115_ok.vanishes tab_ready (by decide +kernel)

theorem d116_vanishes :
    (tab.d116.full K N tab).Vanishes bad value :=
  d116_ok.vanishes tab_ready (by decide +kernel)

theorem d117_vanishes :
    (tab.d117.full K N tab).Vanishes bad value :=
  d117_ok.vanishes tab_ready (by decide +kernel)

theorem d118_vanishes :
    (tab.d118.full K N tab).Vanishes bad value :=
  d118_ok.vanishes tab_ready (by decide +kernel)

theorem d119_vanishes :
    (tab.d119.full K N tab).Vanishes bad value :=
  d119_ok.vanishes tab_ready (by decide +kernel)

theorem d120_vanishes :
    (tab.d120.full K N tab).Vanishes bad value :=
  d120_ok.vanishes tab_ready (by decide +kernel)

theorem d121_vanishes :
    (tab.d121.full K N tab).Vanishes bad value :=
  d121_ok.vanishes tab_ready (by decide +kernel)

theorem d123_vanishes :
    (tab.d123.full K N tab).Vanishes bad value :=
  d123_ok.vanishes tab_ready (by decide +kernel)

theorem d125_vanishes :
    (tab.d125.full K N tab).Vanishes bad value :=
  d125_ok.vanishes tab_ready (by decide +kernel)

theorem d126_vanishes :
    (tab.d126.full K N tab).Vanishes bad value :=
  d126_ok.vanishes tab_ready (by decide +kernel)

theorem d127_vanishes :
    (tab.d127.full K N tab).Vanishes bad value :=
  d127_ok.vanishes tab_ready (by decide +kernel)

theorem d128_vanishes :
    (tab.d128.full K N tab).Vanishes bad value :=
  d128_ok.vanishes tab_ready (by decide +kernel)

theorem d129_vanishes :
    (tab.d129.full K N tab).Vanishes bad value :=
  d129_ok.vanishes tab_ready (by decide +kernel)

theorem d130_vanishes :
    (tab.d130.full K N tab).Vanishes bad value :=
  d130_ok.vanishes tab_ready (by decide +kernel)

theorem d131_vanishes :
    (tab.d131.full K N tab).Vanishes bad value :=
  d131_ok.vanishes tab_ready (by decide +kernel)

theorem d132_vanishes :
    (tab.d132.full K N tab).Vanishes bad value :=
  d132_ok.vanishes tab_ready (by decide +kernel)

theorem d133_vanishes :
    (tab.d133.full K N tab).Vanishes bad value :=
  d133_ok.vanishes tab_ready (by decide +kernel)

theorem d134_vanishes :
    (tab.d134.full K N tab).Vanishes bad value :=
  d134_ok.vanishes tab_ready (by decide +kernel)

theorem d136_vanishes :
    (tab.d136.full K N tab).Vanishes bad value :=
  d136_ok.vanishes tab_ready (by decide +kernel)

theorem d137_vanishes :
    (tab.d137.full K N tab).Vanishes bad value :=
  d137_ok.vanishes tab_ready (by decide +kernel)

theorem d138_vanishes :
    (tab.d138.full K N tab).Vanishes bad value :=
  d138_ok.vanishes tab_ready (by decide +kernel)

theorem d139_vanishes :
    (tab.d139.full K N tab).Vanishes bad value :=
  d139_ok.vanishes tab_ready (by decide +kernel)

theorem d140_vanishes :
    (tab.d140.full K N tab).Vanishes bad value :=
  d140_ok.vanishes tab_ready (by decide +kernel)

theorem d141_vanishes :
    (tab.d141.full K N tab).Vanishes bad value :=
  d141_ok.vanishes tab_ready (by decide +kernel)

theorem d142_vanishes :
    (tab.d142.full K N tab).Vanishes bad value :=
  d142_ok.vanishes tab_ready (by decide +kernel)

theorem d143_vanishes :
    (tab.d143.full K N tab).Vanishes bad value :=
  d143_ok.vanishes tab_ready (by decide +kernel)

theorem d144_vanishes :
    (tab.d144.full K N tab).Vanishes bad value :=
  d144_ok.vanishes tab_ready (by decide +kernel)

theorem d145_vanishes :
    (tab.d145.full K N tab).Vanishes bad value :=
  d145_ok.vanishes tab_ready (by decide +kernel)

theorem d146_vanishes :
    (tab.d146.full K N tab).Vanishes bad value :=
  d146_ok.vanishes tab_ready (by decide +kernel)

theorem d147_vanishes :
    (tab.d147.full K N tab).Vanishes bad value :=
  d147_ok.vanishes tab_ready (by decide +kernel)

theorem d148_vanishes :
    (tab.d148.full K N tab).Vanishes bad value :=
  d148_ok.vanishes tab_ready (by decide +kernel)

theorem d149_vanishes :
    (tab.d149.full K N tab).Vanishes bad value :=
  d149_ok.vanishes tab_ready (by decide +kernel)

theorem d150_vanishes :
    (tab.d150.full K N tab).Vanishes bad value :=
  d150_ok.vanishes tab_ready (by decide +kernel)

theorem d151_vanishes :
    (tab.d151.full K N tab).Vanishes bad value :=
  d151_ok.vanishes tab_ready (by decide +kernel)

theorem d152_vanishes :
    (tab.d152.full K N tab).Vanishes bad value :=
  d152_ok.vanishes tab_ready (by decide +kernel)

theorem d153_vanishes :
    (tab.d153.full K N tab).Vanishes bad value :=
  d153_ok.vanishes tab_ready (by decide +kernel)

theorem d154_vanishes :
    (tab.d154.full K N tab).Vanishes bad value :=
  d154_ok.vanishes tab_ready (by decide +kernel)

theorem d155_vanishes :
    (tab.d155.full K N tab).Vanishes bad value :=
  d155_ok.vanishes tab_ready (by decide +kernel)

theorem d156_vanishes :
    (tab.d156.full K N tab).Vanishes bad value :=
  d156_ok.vanishes tab_ready (by decide +kernel)

theorem d157_vanishes :
    (tab.d157.full K N tab).Vanishes bad value :=
  d157_ok.vanishes tab_ready (by decide +kernel)

theorem d158_vanishes :
    (tab.d158.full K N tab).Vanishes bad value :=
  d158_ok.vanishes tab_ready (by decide +kernel)

theorem d159_vanishes :
    (tab.d159.full K N tab).Vanishes bad value :=
  d159_ok.vanishes tab_ready (by decide +kernel)

theorem d160_vanishes :
    (tab.d160.full K N tab).Vanishes bad value :=
  d160_ok.vanishes tab_ready (by decide +kernel)

theorem d161_vanishes :
    (tab.d161.full K N tab).Vanishes bad value :=
  d161_ok.vanishes tab_ready (by decide +kernel)

theorem d162_vanishes :
    (tab.d162.full K N tab).Vanishes bad value :=
  d162_ok.vanishes tab_ready (by decide +kernel)

theorem d163_vanishes :
    (tab.d163.full K N tab).Vanishes bad value :=
  d163_ok.vanishes tab_ready (by decide +kernel)

theorem d164_vanishes :
    (tab.d164.full K N tab).Vanishes bad value :=
  d164_ok.vanishes tab_ready (by decide +kernel)

theorem d165_vanishes :
    (tab.d165.full K N tab).Vanishes bad value :=
  d165_ok.vanishes tab_ready (by decide +kernel)

theorem d166_vanishes :
    (tab.d166.full K N tab).Vanishes bad value :=
  d166_ok.vanishes tab_ready (by decide +kernel)

theorem d167_vanishes :
    (tab.d167.full K N tab).Vanishes bad value :=
  d167_ok.vanishes tab_ready (by decide +kernel)

theorem d168_vanishes :
    (tab.d168.full K N tab).Vanishes bad value :=
  d168_ok.vanishes tab_ready (by decide +kernel)

theorem d169_vanishes :
    (tab.d169.full K N tab).Vanishes bad value :=
  d169_ok.vanishes tab_ready (by decide +kernel)

theorem d170_vanishes :
    (tab.d170.full K N tab).Vanishes bad value :=
  d170_ok.vanishes tab_ready (by decide +kernel)

theorem d171_vanishes :
    (tab.d171.full K N tab).Vanishes bad value :=
  d171_ok.vanishes tab_ready (by decide +kernel)

theorem d172_vanishes :
    (tab.d172.full K N tab).Vanishes bad value :=
  d172_ok.vanishes tab_ready (by decide +kernel)

theorem d173_vanishes :
    (tab.d173.full K N tab).Vanishes bad value :=
  d173_ok.vanishes tab_ready (by decide +kernel)

theorem d174_vanishes :
    (tab.d174.full K N tab).Vanishes bad value :=
  d174_ok.vanishes tab_ready (by decide +kernel)

theorem d175_vanishes :
    (tab.d175.full K N tab).Vanishes bad value :=
  d175_ok.vanishes tab_ready (by decide +kernel)

theorem d176_vanishes :
    (tab.d176.full K N tab).Vanishes bad value :=
  d176_ok.vanishes tab_ready (by decide +kernel)

theorem d177_vanishes :
    (tab.d177.full K N tab).Vanishes bad value :=
  d177_ok.vanishes tab_ready (by decide +kernel)

theorem d178_vanishes :
    (tab.d178.full K N tab).Vanishes bad value :=
  d178_ok.vanishes tab_ready (by decide +kernel)

theorem d179_vanishes :
    (tab.d179.full K N tab).Vanishes bad value :=
  d179_ok.vanishes tab_ready (by decide +kernel)

theorem d180_vanishes :
    (tab.d180.full K N tab).Vanishes bad value :=
  d180_ok.vanishes tab_ready (by decide +kernel)

theorem d181_vanishes :
    (tab.d181.full K N tab).Vanishes bad value :=
  d181_ok.vanishes tab_ready (by decide +kernel)

theorem d182_vanishes :
    (tab.d182.full K N tab).Vanishes bad value :=
  d182_ok.vanishes tab_ready (by decide +kernel)

theorem d183_vanishes :
    (tab.d183.full K N tab).Vanishes bad value :=
  d183_ok.vanishes tab_ready (by decide +kernel)

theorem d184_vanishes :
    (tab.d184.full K N tab).Vanishes bad value :=
  d184_ok.vanishes tab_ready (by decide +kernel)

theorem d185_vanishes :
    (tab.d185.full K N tab).Vanishes bad value :=
  d185_ok.vanishes tab_ready (by decide +kernel)

theorem d186_vanishes :
    (tab.d186.full K N tab).Vanishes bad value :=
  d186_ok.vanishes tab_ready (by decide +kernel)

theorem d187_vanishes :
    (tab.d187.full K N tab).Vanishes bad value :=
  d187_ok.vanishes tab_ready (by decide +kernel)

theorem d188_vanishes :
    (tab.d188.full K N tab).Vanishes bad value :=
  d188_ok.vanishes tab_ready (by decide +kernel)

theorem d189_vanishes :
    (tab.d189.full K N tab).Vanishes bad value :=
  d189_ok.vanishes tab_ready (by decide +kernel)

theorem d190_vanishes :
    (tab.d190.full K N tab).Vanishes bad value :=
  d190_ok.vanishes tab_ready (by decide +kernel)

theorem d191_vanishes :
    (tab.d191.full K N tab).Vanishes bad value :=
  d191_ok.vanishes tab_ready (by decide +kernel)

theorem d192_vanishes :
    (tab.d192.full K N tab).Vanishes bad value :=
  d192_ok.vanishes tab_ready (by decide +kernel)

theorem d193_vanishes :
    (tab.d193.full K N tab).Vanishes bad value :=
  d193_ok.vanishes tab_ready (by decide +kernel)

theorem d194_vanishes :
    (tab.d194.full K N tab).Vanishes bad value :=
  d194_ok.vanishes tab_ready (by decide +kernel)

theorem d195_vanishes :
    (tab.d195.full K N tab).Vanishes bad value :=
  d195_ok.vanishes tab_ready (by decide +kernel)

theorem d196_vanishes :
    (tab.d196.full K N tab).Vanishes bad value :=
  d196_ok.vanishes tab_ready (by decide +kernel)

theorem d197_vanishes :
    (tab.d197.full K N tab).Vanishes bad value :=
  d197_ok.vanishes tab_ready (by decide +kernel)

theorem d198_vanishes :
    (tab.d198.full K N tab).Vanishes bad value :=
  d198_ok.vanishes tab_ready (by decide +kernel)

theorem d199_vanishes :
    (tab.d199.full K N tab).Vanishes bad value :=
  d199_ok.vanishes tab_ready (by decide +kernel)

theorem d200_vanishes :
    (tab.d200.full K N tab).Vanishes bad value :=
  d200_ok.vanishes tab_ready (by decide +kernel)

theorem d201_vanishes :
    (tab.d201.full K N tab).Vanishes bad value :=
  d201_ok.vanishes tab_ready (by decide +kernel)

theorem d203_vanishes :
    (tab.d203.full K N tab).Vanishes bad value :=
  d203_ok.vanishes tab_ready (by decide +kernel)

theorem d204_vanishes :
    (tab.d204.full K N tab).Vanishes bad value :=
  d204_ok.vanishes tab_ready (by decide +kernel)

theorem d205_vanishes :
    (tab.d205.full K N tab).Vanishes bad value :=
  d205_ok.vanishes tab_ready (by decide +kernel)

theorem d206_vanishes :
    (tab.d206.full K N tab).Vanishes bad value :=
  d206_ok.vanishes tab_ready (by decide +kernel)

theorem d207_vanishes :
    (tab.d207.full K N tab).Vanishes bad value :=
  d207_ok.vanishes tab_ready (by decide +kernel)

theorem r210_vanishes :
    (tab.r210.full K N tab).Vanishes bad value :=
  r210_ok.vanishes tab_ready (by decide +kernel)

theorem r212_vanishes :
    (tab.r212.full K N tab).Vanishes bad value :=
  r212_ok.vanishes tab_ready (by decide +kernel)

theorem r214_vanishes :
    (tab.r214.full K N tab).Vanishes bad value :=
  r214_ok.vanishes tab_ready (by decide +kernel)

theorem r216_vanishes :
    (tab.r216.full K N tab).Vanishes bad value :=
  r216_ok.vanishes tab_ready (by decide +kernel)

theorem r217_vanishes :
    (tab.r217.full K N tab).Vanishes bad value :=
  r217_ok.vanishes tab_ready (by decide +kernel)

theorem r219_vanishes :
    (tab.r219.full K N tab).Vanishes bad value :=
  r219_ok.vanishes tab_ready (by decide +kernel)

theorem r220_vanishes :
    (tab.r220.full K N tab).Vanishes bad value :=
  r220_ok.vanishes tab_ready (by decide +kernel)

theorem r221_vanishes :
    (tab.r221.full K N tab).Vanishes bad value :=
  r221_ok.vanishes tab_ready (by decide +kernel)

theorem r222_vanishes :
    (tab.r222.full K N tab).Vanishes bad value :=
  r222_ok.vanishes tab_ready (by decide +kernel)

theorem r223_vanishes :
    (tab.r223.full K N tab).Vanishes bad value :=
  r223_ok.vanishes tab_ready (by decide +kernel)

theorem r225_vanishes :
    (tab.r225.full K N tab).Vanishes bad value :=
  r225_ok.vanishes tab_ready (by decide +kernel)

theorem r226_vanishes :
    (tab.r226.full K N tab).Vanishes bad value :=
  r226_ok.vanishes tab_ready (by decide +kernel)

theorem r227_vanishes :
    (tab.r227.full K N tab).Vanishes bad value :=
  r227_ok.vanishes tab_ready (by decide +kernel)

theorem r228_vanishes :
    (tab.r228.full K N tab).Vanishes bad value :=
  r228_ok.vanishes tab_ready (by decide +kernel)

theorem r229_vanishes :
    (tab.r229.full K N tab).Vanishes bad value :=
  r229_ok.vanishes tab_ready (by decide +kernel)

theorem r230_vanishes :
    (tab.r230.full K N tab).Vanishes bad value :=
  r230_ok.vanishes tab_ready (by decide +kernel)

theorem r231_vanishes :
    (tab.r231.full K N tab).Vanishes bad value :=
  r231_ok.vanishes tab_ready (by decide +kernel)

theorem r232_vanishes :
    (tab.r232.full K N tab).Vanishes bad value :=
  r232_ok.vanishes tab_ready (by decide +kernel)

theorem r233_vanishes :
    (tab.r233.full K N tab).Vanishes bad value :=
  r233_ok.vanishes tab_ready (by decide +kernel)

theorem r234_vanishes :
    (tab.r234.full K N tab).Vanishes bad value :=
  r234_ok.vanishes tab_ready (by decide +kernel)

theorem r235_vanishes :
    (tab.r235.full K N tab).Vanishes bad value :=
  r235_ok.vanishes tab_ready (by decide +kernel)

theorem r236_vanishes :
    (tab.r236.full K N tab).Vanishes bad value :=
  r236_ok.vanishes tab_ready (by decide +kernel)

theorem r237_vanishes :
    (tab.r237.full K N tab).Vanishes bad value :=
  r237_ok.vanishes tab_ready (by decide +kernel)

theorem r238_vanishes :
    (tab.r238.full K N tab).Vanishes bad value :=
  r238_ok.vanishes tab_ready (by decide +kernel)

theorem r239_vanishes :
    (tab.r239.full K N tab).Vanishes bad value :=
  r239_ok.vanishes tab_ready (by decide +kernel)

theorem r240_vanishes :
    (tab.r240.full K N tab).Vanishes bad value :=
  r240_ok.vanishes tab_ready (by decide +kernel)

theorem r241_vanishes :
    (tab.r241.full K N tab).Vanishes bad value :=
  r241_ok.vanishes tab_ready (by decide +kernel)

theorem r243_vanishes :
    (tab.r243.full K N tab).Vanishes bad value :=
  r243_ok.vanishes tab_ready (by decide +kernel)

theorem r244_vanishes :
    (tab.r244.full K N tab).Vanishes bad value :=
  r244_ok.vanishes tab_ready (by decide +kernel)

theorem r245_vanishes :
    (tab.r245.full K N tab).Vanishes bad value :=
  r245_ok.vanishes tab_ready (by decide +kernel)

theorem r247_vanishes :
    (tab.r247.full K N tab).Vanishes bad value :=
  r247_ok.vanishes tab_ready (by decide +kernel)

theorem r248_vanishes :
    (tab.r248.full K N tab).Vanishes bad value :=
  r248_ok.vanishes tab_ready (by decide +kernel)

theorem r249_vanishes :
    (tab.r249.full K N tab).Vanishes bad value :=
  r249_ok.vanishes tab_ready (by decide +kernel)

theorem r250_vanishes :
    (tab.r250.full K N tab).Vanishes bad value :=
  r250_ok.vanishes tab_ready (by decide +kernel)

theorem r251_vanishes :
    (tab.r251.full K N tab).Vanishes bad value :=
  r251_ok.vanishes tab_ready (by decide +kernel)

theorem r252_vanishes :
    (tab.r252.full K N tab).Vanishes bad value :=
  r252_ok.vanishes tab_ready (by decide +kernel)

theorem r253_vanishes :
    (tab.r253.full K N tab).Vanishes bad value :=
  r253_ok.vanishes tab_ready (by decide +kernel)

theorem r255_vanishes :
    (tab.r255.full K N tab).Vanishes bad value :=
  r255_ok.vanishes tab_ready (by decide +kernel)

theorem r256_vanishes :
    (tab.r256.full K N tab).Vanishes bad value :=
  r256_ok.vanishes tab_ready (by decide +kernel)

theorem r260_vanishes :
    (tab.r260.full K N tab).Vanishes bad value :=
  r260_ok.vanishes tab_ready (by decide +kernel)

theorem r261_vanishes :
    (tab.r261.full K N tab).Vanishes bad value :=
  r261_ok.vanishes tab_ready (by decide +kernel)

theorem r262_vanishes :
    (tab.r262.full K N tab).Vanishes bad value :=
  r262_ok.vanishes tab_ready (by decide +kernel)

theorem r264_vanishes :
    (tab.r264.full K N tab).Vanishes bad value :=
  r264_ok.vanishes tab_ready (by decide +kernel)

theorem r265_vanishes :
    (tab.r265.full K N tab).Vanishes bad value :=
  r265_ok.vanishes tab_ready (by decide +kernel)

theorem r266_vanishes :
    (tab.r266.full K N tab).Vanishes bad value :=
  r266_ok.vanishes tab_ready (by decide +kernel)

theorem r267_vanishes :
    (tab.r267.full K N tab).Vanishes bad value :=
  r267_ok.vanishes tab_ready (by decide +kernel)

theorem r269_vanishes :
    (tab.r269.full K N tab).Vanishes bad value :=
  r269_ok.vanishes tab_ready (by decide +kernel)

theorem r270_vanishes :
    (tab.r270.full K N tab).Vanishes bad value :=
  r270_ok.vanishes tab_ready (by decide +kernel)

theorem r271_vanishes :
    (tab.r271.full K N tab).Vanishes bad value :=
  r271_ok.vanishes tab_ready (by decide +kernel)

end QED.FourLoop.LoopC.NumC.System
