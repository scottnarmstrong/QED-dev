/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.Ready
public import QED.FourLoop.LoopB.NumB.System.Rows0
public import QED.FourLoop.LoopB.NumB.System.Rows1

/-!
# The relations of the certificates at `d = 4`, part 0

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopB.NumB.System

variable {bad : Finset ℝ}

theorem d0_vanishes : (tab.d0.full K N tab).Vanishes bad value :=
  d0_ok.vanishes tab_ready (by decide +kernel)

theorem d1_vanishes : (tab.d1.full K N tab).Vanishes bad value :=
  d1_ok.vanishes tab_ready (by decide +kernel)

theorem d2_vanishes : (tab.d2.full K N tab).Vanishes bad value :=
  d2_ok.vanishes tab_ready (by decide +kernel)

theorem d3_vanishes : (tab.d3.full K N tab).Vanishes bad value :=
  d3_ok.vanishes tab_ready (by decide +kernel)

theorem d4_vanishes : (tab.d4.full K N tab).Vanishes bad value :=
  d4_ok.vanishes tab_ready (by decide +kernel)

theorem d5_vanishes : (tab.d5.full K N tab).Vanishes bad value :=
  d5_ok.vanishes tab_ready (by decide +kernel)

theorem d6_vanishes : (tab.d6.full K N tab).Vanishes bad value :=
  d6_ok.vanishes tab_ready (by decide +kernel)

theorem d7_vanishes : (tab.d7.full K N tab).Vanishes bad value :=
  d7_ok.vanishes tab_ready (by decide +kernel)

theorem d8_vanishes : (tab.d8.full K N tab).Vanishes bad value :=
  d8_ok.vanishes tab_ready (by decide +kernel)

theorem d9_vanishes : (tab.d9.full K N tab).Vanishes bad value :=
  d9_ok.vanishes tab_ready (by decide +kernel)

theorem d10_vanishes : (tab.d10.full K N tab).Vanishes bad value :=
  d10_ok.vanishes tab_ready (by decide +kernel)

theorem d11_vanishes : (tab.d11.full K N tab).Vanishes bad value :=
  d11_ok.vanishes tab_ready (by decide +kernel)

theorem d12_vanishes : (tab.d12.full K N tab).Vanishes bad value :=
  d12_ok.vanishes tab_ready (by decide +kernel)

theorem d13_vanishes : (tab.d13.full K N tab).Vanishes bad value :=
  d13_ok.vanishes tab_ready (by decide +kernel)

theorem d14_vanishes : (tab.d14.full K N tab).Vanishes bad value :=
  d14_ok.vanishes tab_ready (by decide +kernel)

theorem d15_vanishes : (tab.d15.full K N tab).Vanishes bad value :=
  d15_ok.vanishes tab_ready (by decide +kernel)

theorem d16_vanishes : (tab.d16.full K N tab).Vanishes bad value :=
  d16_ok.vanishes tab_ready (by decide +kernel)

theorem d17_vanishes : (tab.d17.full K N tab).Vanishes bad value :=
  d17_ok.vanishes tab_ready (by decide +kernel)

theorem d18_vanishes : (tab.d18.full K N tab).Vanishes bad value :=
  d18_ok.vanishes tab_ready (by decide +kernel)

theorem d19_vanishes : (tab.d19.full K N tab).Vanishes bad value :=
  d19_ok.vanishes tab_ready (by decide +kernel)

theorem d20_vanishes : (tab.d20.full K N tab).Vanishes bad value :=
  d20_ok.vanishes tab_ready (by decide +kernel)

theorem d21_vanishes : (tab.d21.full K N tab).Vanishes bad value :=
  d21_ok.vanishes tab_ready (by decide +kernel)

theorem d22_vanishes : (tab.d22.full K N tab).Vanishes bad value :=
  d22_ok.vanishes tab_ready (by decide +kernel)

theorem d23_vanishes : (tab.d23.full K N tab).Vanishes bad value :=
  d23_ok.vanishes tab_ready (by decide +kernel)

theorem d24_vanishes : (tab.d24.full K N tab).Vanishes bad value :=
  d24_ok.vanishes tab_ready (by decide +kernel)

theorem d25_vanishes : (tab.d25.full K N tab).Vanishes bad value :=
  d25_ok.vanishes tab_ready (by decide +kernel)

theorem d26_vanishes : (tab.d26.full K N tab).Vanishes bad value :=
  d26_ok.vanishes tab_ready (by decide +kernel)

theorem d27_vanishes : (tab.d27.full K N tab).Vanishes bad value :=
  d27_ok.vanishes tab_ready (by decide +kernel)

theorem d28_vanishes : (tab.d28.full K N tab).Vanishes bad value :=
  d28_ok.vanishes tab_ready (by decide +kernel)

theorem d29_vanishes : (tab.d29.full K N tab).Vanishes bad value :=
  d29_ok.vanishes tab_ready (by decide +kernel)

theorem d30_vanishes : (tab.d30.full K N tab).Vanishes bad value :=
  d30_ok.vanishes tab_ready (by decide +kernel)

theorem d31_vanishes : (tab.d31.full K N tab).Vanishes bad value :=
  d31_ok.vanishes tab_ready (by decide +kernel)

theorem d32_vanishes : (tab.d32.full K N tab).Vanishes bad value :=
  d32_ok.vanishes tab_ready (by decide +kernel)

theorem d33_vanishes : (tab.d33.full K N tab).Vanishes bad value :=
  d33_ok.vanishes tab_ready (by decide +kernel)

theorem d34_vanishes : (tab.d34.full K N tab).Vanishes bad value :=
  d34_ok.vanishes tab_ready (by decide +kernel)

theorem d35_vanishes : (tab.d35.full K N tab).Vanishes bad value :=
  d35_ok.vanishes tab_ready (by decide +kernel)

theorem d36_vanishes : (tab.d36.full K N tab).Vanishes bad value :=
  d36_ok.vanishes tab_ready (by decide +kernel)

theorem d37_vanishes : (tab.d37.full K N tab).Vanishes bad value :=
  d37_ok.vanishes tab_ready (by decide +kernel)

theorem d38_vanishes : (tab.d38.full K N tab).Vanishes bad value :=
  d38_ok.vanishes tab_ready (by decide +kernel)

theorem d39_vanishes : (tab.d39.full K N tab).Vanishes bad value :=
  d39_ok.vanishes tab_ready (by decide +kernel)

theorem d40_vanishes : (tab.d40.full K N tab).Vanishes bad value :=
  d40_ok.vanishes tab_ready (by decide +kernel)

theorem d41_vanishes : (tab.d41.full K N tab).Vanishes bad value :=
  d41_ok.vanishes tab_ready (by decide +kernel)

theorem d42_vanishes : (tab.d42.full K N tab).Vanishes bad value :=
  d42_ok.vanishes tab_ready (by decide +kernel)

theorem d43_vanishes : (tab.d43.full K N tab).Vanishes bad value :=
  d43_ok.vanishes tab_ready (by decide +kernel)

theorem d44_vanishes : (tab.d44.full K N tab).Vanishes bad value :=
  d44_ok.vanishes tab_ready (by decide +kernel)

theorem d45_vanishes : (tab.d45.full K N tab).Vanishes bad value :=
  d45_ok.vanishes tab_ready (by decide +kernel)

theorem d46_vanishes : (tab.d46.full K N tab).Vanishes bad value :=
  d46_ok.vanishes tab_ready (by decide +kernel)

theorem d47_vanishes : (tab.d47.full K N tab).Vanishes bad value :=
  d47_ok.vanishes tab_ready (by decide +kernel)

theorem d48_vanishes : (tab.d48.full K N tab).Vanishes bad value :=
  d48_ok.vanishes tab_ready (by decide +kernel)

theorem d49_vanishes : (tab.d49.full K N tab).Vanishes bad value :=
  d49_ok.vanishes tab_ready (by decide +kernel)

theorem d50_vanishes : (tab.d50.full K N tab).Vanishes bad value :=
  d50_ok.vanishes tab_ready (by decide +kernel)

theorem d51_vanishes : (tab.d51.full K N tab).Vanishes bad value :=
  d51_ok.vanishes tab_ready (by decide +kernel)

theorem d52_vanishes : (tab.d52.full K N tab).Vanishes bad value :=
  d52_ok.vanishes tab_ready (by decide +kernel)

theorem d53_vanishes : (tab.d53.full K N tab).Vanishes bad value :=
  d53_ok.vanishes tab_ready (by decide +kernel)

theorem d54_vanishes : (tab.d54.full K N tab).Vanishes bad value :=
  d54_ok.vanishes tab_ready (by decide +kernel)

theorem d55_vanishes : (tab.d55.full K N tab).Vanishes bad value :=
  d55_ok.vanishes tab_ready (by decide +kernel)

theorem d56_vanishes : (tab.d56.full K N tab).Vanishes bad value :=
  d56_ok.vanishes tab_ready (by decide +kernel)

theorem d57_vanishes : (tab.d57.full K N tab).Vanishes bad value :=
  d57_ok.vanishes tab_ready (by decide +kernel)

theorem d58_vanishes : (tab.d58.full K N tab).Vanishes bad value :=
  d58_ok.vanishes tab_ready (by decide +kernel)

theorem d59_vanishes : (tab.d59.full K N tab).Vanishes bad value :=
  d59_ok.vanishes tab_ready (by decide +kernel)

theorem d60_vanishes : (tab.d60.full K N tab).Vanishes bad value :=
  d60_ok.vanishes tab_ready (by decide +kernel)

theorem d61_vanishes : (tab.d61.full K N tab).Vanishes bad value :=
  d61_ok.vanishes tab_ready (by decide +kernel)

theorem d62_vanishes : (tab.d62.full K N tab).Vanishes bad value :=
  d62_ok.vanishes tab_ready (by decide +kernel)

theorem d63_vanishes : (tab.d63.full K N tab).Vanishes bad value :=
  d63_ok.vanishes tab_ready (by decide +kernel)

theorem d64_vanishes : (tab.d64.full K N tab).Vanishes bad value :=
  d64_ok.vanishes tab_ready (by decide +kernel)

theorem d65_vanishes : (tab.d65.full K N tab).Vanishes bad value :=
  d65_ok.vanishes tab_ready (by decide +kernel)

theorem d66_vanishes : (tab.d66.full K N tab).Vanishes bad value :=
  d66_ok.vanishes tab_ready (by decide +kernel)

theorem d67_vanishes : (tab.d67.full K N tab).Vanishes bad value :=
  d67_ok.vanishes tab_ready (by decide +kernel)

theorem d68_vanishes : (tab.d68.full K N tab).Vanishes bad value :=
  d68_ok.vanishes tab_ready (by decide +kernel)

theorem d69_vanishes : (tab.d69.full K N tab).Vanishes bad value :=
  d69_ok.vanishes tab_ready (by decide +kernel)

theorem d70_vanishes : (tab.d70.full K N tab).Vanishes bad value :=
  d70_ok.vanishes tab_ready (by decide +kernel)

theorem d71_vanishes : (tab.d71.full K N tab).Vanishes bad value :=
  d71_ok.vanishes tab_ready (by decide +kernel)

theorem d72_vanishes : (tab.d72.full K N tab).Vanishes bad value :=
  d72_ok.vanishes tab_ready (by decide +kernel)

theorem d73_vanishes : (tab.d73.full K N tab).Vanishes bad value :=
  d73_ok.vanishes tab_ready (by decide +kernel)

theorem d74_vanishes : (tab.d74.full K N tab).Vanishes bad value :=
  d74_ok.vanishes tab_ready (by decide +kernel)

theorem d75_vanishes : (tab.d75.full K N tab).Vanishes bad value :=
  d75_ok.vanishes tab_ready (by decide +kernel)

theorem d76_vanishes : (tab.d76.full K N tab).Vanishes bad value :=
  d76_ok.vanishes tab_ready (by decide +kernel)

theorem d77_vanishes : (tab.d77.full K N tab).Vanishes bad value :=
  d77_ok.vanishes tab_ready (by decide +kernel)

theorem d78_vanishes : (tab.d78.full K N tab).Vanishes bad value :=
  d78_ok.vanishes tab_ready (by decide +kernel)

theorem d79_vanishes : (tab.d79.full K N tab).Vanishes bad value :=
  d79_ok.vanishes tab_ready (by decide +kernel)

theorem d80_vanishes : (tab.d80.full K N tab).Vanishes bad value :=
  d80_ok.vanishes tab_ready (by decide +kernel)

theorem d81_vanishes : (tab.d81.full K N tab).Vanishes bad value :=
  d81_ok.vanishes tab_ready (by decide +kernel)

theorem d82_vanishes : (tab.d82.full K N tab).Vanishes bad value :=
  d82_ok.vanishes tab_ready (by decide +kernel)

theorem d83_vanishes : (tab.d83.full K N tab).Vanishes bad value :=
  d83_ok.vanishes tab_ready (by decide +kernel)

theorem d84_vanishes : (tab.d84.full K N tab).Vanishes bad value :=
  d84_ok.vanishes tab_ready (by decide +kernel)

theorem d85_vanishes : (tab.d85.full K N tab).Vanishes bad value :=
  d85_ok.vanishes tab_ready (by decide +kernel)

theorem d86_vanishes : (tab.d86.full K N tab).Vanishes bad value :=
  d86_ok.vanishes tab_ready (by decide +kernel)

theorem d87_vanishes : (tab.d87.full K N tab).Vanishes bad value :=
  d87_ok.vanishes tab_ready (by decide +kernel)

theorem d88_vanishes : (tab.d88.full K N tab).Vanishes bad value :=
  d88_ok.vanishes tab_ready (by decide +kernel)

theorem d89_vanishes : (tab.d89.full K N tab).Vanishes bad value :=
  d89_ok.vanishes tab_ready (by decide +kernel)

theorem d90_vanishes : (tab.d90.full K N tab).Vanishes bad value :=
  d90_ok.vanishes tab_ready (by decide +kernel)

theorem d91_vanishes : (tab.d91.full K N tab).Vanishes bad value :=
  d91_ok.vanishes tab_ready (by decide +kernel)

theorem d92_vanishes : (tab.d92.full K N tab).Vanishes bad value :=
  d92_ok.vanishes tab_ready (by decide +kernel)

theorem d93_vanishes : (tab.d93.full K N tab).Vanishes bad value :=
  d93_ok.vanishes tab_ready (by decide +kernel)

theorem d94_vanishes : (tab.d94.full K N tab).Vanishes bad value :=
  d94_ok.vanishes tab_ready (by decide +kernel)

theorem d95_vanishes : (tab.d95.full K N tab).Vanishes bad value :=
  d95_ok.vanishes tab_ready (by decide +kernel)

theorem d96_vanishes : (tab.d96.full K N tab).Vanishes bad value :=
  d96_ok.vanishes tab_ready (by decide +kernel)

theorem d97_vanishes : (tab.d97.full K N tab).Vanishes bad value :=
  d97_ok.vanishes tab_ready (by decide +kernel)

theorem d98_vanishes : (tab.d98.full K N tab).Vanishes bad value :=
  d98_ok.vanishes tab_ready (by decide +kernel)

theorem d99_vanishes : (tab.d99.full K N tab).Vanishes bad value :=
  d99_ok.vanishes tab_ready (by decide +kernel)

theorem d100_vanishes : (tab.d100.full K N tab).Vanishes bad value :=
  d100_ok.vanishes tab_ready (by decide +kernel)

theorem d101_vanishes : (tab.d101.full K N tab).Vanishes bad value :=
  d101_ok.vanishes tab_ready (by decide +kernel)

theorem d102_vanishes : (tab.d102.full K N tab).Vanishes bad value :=
  d102_ok.vanishes tab_ready (by decide +kernel)

theorem d103_vanishes : (tab.d103.full K N tab).Vanishes bad value :=
  d103_ok.vanishes tab_ready (by decide +kernel)

theorem d104_vanishes : (tab.d104.full K N tab).Vanishes bad value :=
  d104_ok.vanishes tab_ready (by decide +kernel)

theorem d105_vanishes : (tab.d105.full K N tab).Vanishes bad value :=
  d105_ok.vanishes tab_ready (by decide +kernel)

theorem d106_vanishes : (tab.d106.full K N tab).Vanishes bad value :=
  d106_ok.vanishes tab_ready (by decide +kernel)

theorem d107_vanishes : (tab.d107.full K N tab).Vanishes bad value :=
  d107_ok.vanishes tab_ready (by decide +kernel)

theorem d108_vanishes : (tab.d108.full K N tab).Vanishes bad value :=
  d108_ok.vanishes tab_ready (by decide +kernel)

theorem d109_vanishes : (tab.d109.full K N tab).Vanishes bad value :=
  d109_ok.vanishes tab_ready (by decide +kernel)

theorem d110_vanishes : (tab.d110.full K N tab).Vanishes bad value :=
  d110_ok.vanishes tab_ready (by decide +kernel)

theorem d111_vanishes : (tab.d111.full K N tab).Vanishes bad value :=
  d111_ok.vanishes tab_ready (by decide +kernel)

theorem d112_vanishes : (tab.d112.full K N tab).Vanishes bad value :=
  d112_ok.vanishes tab_ready (by decide +kernel)

theorem d113_vanishes : (tab.d113.full K N tab).Vanishes bad value :=
  d113_ok.vanishes tab_ready (by decide +kernel)

theorem d114_vanishes : (tab.d114.full K N tab).Vanishes bad value :=
  d114_ok.vanishes tab_ready (by decide +kernel)

theorem d115_vanishes : (tab.d115.full K N tab).Vanishes bad value :=
  d115_ok.vanishes tab_ready (by decide +kernel)

theorem d116_vanishes : (tab.d116.full K N tab).Vanishes bad value :=
  d116_ok.vanishes tab_ready (by decide +kernel)

theorem d117_vanishes : (tab.d117.full K N tab).Vanishes bad value :=
  d117_ok.vanishes tab_ready (by decide +kernel)

theorem d118_vanishes : (tab.d118.full K N tab).Vanishes bad value :=
  d118_ok.vanishes tab_ready (by decide +kernel)

theorem d119_vanishes : (tab.d119.full K N tab).Vanishes bad value :=
  d119_ok.vanishes tab_ready (by decide +kernel)

theorem d120_vanishes : (tab.d120.full K N tab).Vanishes bad value :=
  d120_ok.vanishes tab_ready (by decide +kernel)

theorem d121_vanishes : (tab.d121.full K N tab).Vanishes bad value :=
  d121_ok.vanishes tab_ready (by decide +kernel)

theorem d122_vanishes : (tab.d122.full K N tab).Vanishes bad value :=
  d122_ok.vanishes tab_ready (by decide +kernel)

theorem d123_vanishes : (tab.d123.full K N tab).Vanishes bad value :=
  d123_ok.vanishes tab_ready (by decide +kernel)

theorem d124_vanishes : (tab.d124.full K N tab).Vanishes bad value :=
  d124_ok.vanishes tab_ready (by decide +kernel)

theorem d125_vanishes : (tab.d125.full K N tab).Vanishes bad value :=
  d125_ok.vanishes tab_ready (by decide +kernel)

theorem d126_vanishes : (tab.d126.full K N tab).Vanishes bad value :=
  d126_ok.vanishes tab_ready (by decide +kernel)

theorem d127_vanishes : (tab.d127.full K N tab).Vanishes bad value :=
  d127_ok.vanishes tab_ready (by decide +kernel)

theorem d128_vanishes : (tab.d128.full K N tab).Vanishes bad value :=
  d128_ok.vanishes tab_ready (by decide +kernel)

theorem d129_vanishes : (tab.d129.full K N tab).Vanishes bad value :=
  d129_ok.vanishes tab_ready (by decide +kernel)

theorem d130_vanishes : (tab.d130.full K N tab).Vanishes bad value :=
  d130_ok.vanishes tab_ready (by decide +kernel)

theorem d131_vanishes : (tab.d131.full K N tab).Vanishes bad value :=
  d131_ok.vanishes tab_ready (by decide +kernel)

theorem d132_vanishes : (tab.d132.full K N tab).Vanishes bad value :=
  d132_ok.vanishes tab_ready (by decide +kernel)

theorem d133_vanishes : (tab.d133.full K N tab).Vanishes bad value :=
  d133_ok.vanishes tab_ready (by decide +kernel)

theorem d134_vanishes : (tab.d134.full K N tab).Vanishes bad value :=
  d134_ok.vanishes tab_ready (by decide +kernel)

theorem d135_vanishes : (tab.d135.full K N tab).Vanishes bad value :=
  d135_ok.vanishes tab_ready (by decide +kernel)

theorem d136_vanishes : (tab.d136.full K N tab).Vanishes bad value :=
  d136_ok.vanishes tab_ready (by decide +kernel)

theorem d137_vanishes : (tab.d137.full K N tab).Vanishes bad value :=
  d137_ok.vanishes tab_ready (by decide +kernel)

theorem d138_vanishes : (tab.d138.full K N tab).Vanishes bad value :=
  d138_ok.vanishes tab_ready (by decide +kernel)

theorem d139_vanishes : (tab.d139.full K N tab).Vanishes bad value :=
  d139_ok.vanishes tab_ready (by decide +kernel)

theorem d140_vanishes : (tab.d140.full K N tab).Vanishes bad value :=
  d140_ok.vanishes tab_ready (by decide +kernel)

theorem d141_vanishes : (tab.d141.full K N tab).Vanishes bad value :=
  d141_ok.vanishes tab_ready (by decide +kernel)

theorem d142_vanishes : (tab.d142.full K N tab).Vanishes bad value :=
  d142_ok.vanishes tab_ready (by decide +kernel)

theorem d143_vanishes : (tab.d143.full K N tab).Vanishes bad value :=
  d143_ok.vanishes tab_ready (by decide +kernel)

theorem d144_vanishes : (tab.d144.full K N tab).Vanishes bad value :=
  d144_ok.vanishes tab_ready (by decide +kernel)

theorem d145_vanishes : (tab.d145.full K N tab).Vanishes bad value :=
  d145_ok.vanishes tab_ready (by decide +kernel)

theorem d146_vanishes : (tab.d146.full K N tab).Vanishes bad value :=
  d146_ok.vanishes tab_ready (by decide +kernel)

theorem d147_vanishes : (tab.d147.full K N tab).Vanishes bad value :=
  d147_ok.vanishes tab_ready (by decide +kernel)

theorem d148_vanishes : (tab.d148.full K N tab).Vanishes bad value :=
  d148_ok.vanishes tab_ready (by decide +kernel)

theorem d149_vanishes : (tab.d149.full K N tab).Vanishes bad value :=
  d149_ok.vanishes tab_ready (by decide +kernel)

theorem d150_vanishes : (tab.d150.full K N tab).Vanishes bad value :=
  d150_ok.vanishes tab_ready (by decide +kernel)

theorem d151_vanishes : (tab.d151.full K N tab).Vanishes bad value :=
  d151_ok.vanishes tab_ready (by decide +kernel)

theorem d152_vanishes : (tab.d152.full K N tab).Vanishes bad value :=
  d152_ok.vanishes tab_ready (by decide +kernel)

theorem d153_vanishes : (tab.d153.full K N tab).Vanishes bad value :=
  d153_ok.vanishes tab_ready (by decide +kernel)

theorem d154_vanishes : (tab.d154.full K N tab).Vanishes bad value :=
  d154_ok.vanishes tab_ready (by decide +kernel)

theorem r171_vanishes : (tab.r171.full K N tab).Vanishes bad value :=
  r171_ok.vanishes tab_ready (by decide +kernel)

theorem r173_vanishes : (tab.r173.full K N tab).Vanishes bad value :=
  r173_ok.vanishes tab_ready (by decide +kernel)

theorem r178_vanishes : (tab.r178.full K N tab).Vanishes bad value :=
  r178_ok.vanishes tab_ready (by decide +kernel)

theorem r186_vanishes : (tab.r186.full K N tab).Vanishes bad value :=
  r186_ok.vanishes tab_ready (by decide +kernel)

theorem r188_vanishes : (tab.r188.full K N tab).Vanishes bad value :=
  r188_ok.vanishes tab_ready (by decide +kernel)

theorem r189_vanishes : (tab.r189.full K N tab).Vanishes bad value :=
  r189_ok.vanishes tab_ready (by decide +kernel)

theorem r190_vanishes : (tab.r190.full K N tab).Vanishes bad value :=
  r190_ok.vanishes tab_ready (by decide +kernel)

theorem r192_vanishes : (tab.r192.full K N tab).Vanishes bad value :=
  r192_ok.vanishes tab_ready (by decide +kernel)

theorem r198_vanishes : (tab.r198.full K N tab).Vanishes bad value :=
  r198_ok.vanishes tab_ready (by decide +kernel)

theorem r209_vanishes : (tab.r209.full K N tab).Vanishes bad value :=
  r209_ok.vanishes tab_ready (by decide +kernel)

theorem r210_vanishes : (tab.r210.full K N tab).Vanishes bad value :=
  r210_ok.vanishes tab_ready (by decide +kernel)

theorem r211_vanishes : (tab.r211.full K N tab).Vanishes bad value :=
  r211_ok.vanishes tab_ready (by decide +kernel)

theorem r212_vanishes : (tab.r212.full K N tab).Vanishes bad value :=
  r212_ok.vanishes tab_ready (by decide +kernel)

theorem r214_vanishes : (tab.r214.full K N tab).Vanishes bad value :=
  r214_ok.vanishes tab_ready (by decide +kernel)

theorem r215_vanishes : (tab.r215.full K N tab).Vanishes bad value :=
  r215_ok.vanishes tab_ready (by decide +kernel)

theorem r216_vanishes : (tab.r216.full K N tab).Vanishes bad value :=
  r216_ok.vanishes tab_ready (by decide +kernel)

theorem r222_vanishes : (tab.r222.full K N tab).Vanishes bad value :=
  r222_ok.vanishes tab_ready (by decide +kernel)

theorem r229_vanishes : (tab.r229.full K N tab).Vanishes bad value :=
  r229_ok.vanishes tab_ready (by decide +kernel)

theorem r230_vanishes : (tab.r230.full K N tab).Vanishes bad value :=
  r230_ok.vanishes tab_ready (by decide +kernel)

theorem r234_vanishes : (tab.r234.full K N tab).Vanishes bad value :=
  r234_ok.vanishes tab_ready (by decide +kernel)

theorem r242_vanishes : (tab.r242.full K N tab).Vanishes bad value :=
  r242_ok.vanishes tab_ready (by decide +kernel)

theorem r246_vanishes : (tab.r246.full K N tab).Vanishes bad value :=
  r246_ok.vanishes tab_ready (by decide +kernel)

theorem r262_vanishes : (tab.r262.full K N tab).Vanishes bad value :=
  r262_ok.vanishes tab_ready (by decide +kernel)

theorem r264_vanishes : (tab.r264.full K N tab).Vanishes bad value :=
  r264_ok.vanishes tab_ready (by decide +kernel)

theorem r265_vanishes : (tab.r265.full K N tab).Vanishes bad value :=
  r265_ok.vanishes tab_ready (by decide +kernel)

theorem r266_vanishes : (tab.r266.full K N tab).Vanishes bad value :=
  r266_ok.vanishes tab_ready (by decide +kernel)

theorem r267_vanishes : (tab.r267.full K N tab).Vanishes bad value :=
  r267_ok.vanishes tab_ready (by decide +kernel)

theorem r268_vanishes : (tab.r268.full K N tab).Vanishes bad value :=
  r268_ok.vanishes tab_ready (by decide +kernel)

theorem r269_vanishes : (tab.r269.full K N tab).Vanishes bad value :=
  r269_ok.vanishes tab_ready (by decide +kernel)

theorem r270_vanishes : (tab.r270.full K N tab).Vanishes bad value :=
  r270_ok.vanishes tab_ready (by decide +kernel)

theorem r271_vanishes : (tab.r271.full K N tab).Vanishes bad value :=
  r271_ok.vanishes tab_ready (by decide +kernel)

theorem r272_vanishes : (tab.r272.full K N tab).Vanishes bad value :=
  r272_ok.vanishes tab_ready (by decide +kernel)

theorem r273_vanishes : (tab.r273.full K N tab).Vanishes bad value :=
  r273_ok.vanishes tab_ready (by decide +kernel)

theorem r288_vanishes : (tab.r288.full K N tab).Vanishes bad value :=
  r288_ok.vanishes tab_ready (by decide +kernel)

theorem r289_vanishes : (tab.r289.full K N tab).Vanishes bad value :=
  r289_ok.vanishes tab_ready (by decide +kernel)

theorem r290_vanishes : (tab.r290.full K N tab).Vanishes bad value :=
  r290_ok.vanishes tab_ready (by decide +kernel)

theorem r291_vanishes : (tab.r291.full K N tab).Vanishes bad value :=
  r291_ok.vanishes tab_ready (by decide +kernel)

theorem r311_vanishes : (tab.r311.full K N tab).Vanishes bad value :=
  r311_ok.vanishes tab_ready (by decide +kernel)

theorem r312_vanishes : (tab.r312.full K N tab).Vanishes bad value :=
  r312_ok.vanishes tab_ready (by decide +kernel)

theorem r313_vanishes : (tab.r313.full K N tab).Vanishes bad value :=
  r313_ok.vanishes tab_ready (by decide +kernel)

theorem r323_vanishes : (tab.r323.full K N tab).Vanishes bad value :=
  r323_ok.vanishes tab_ready (by decide +kernel)

theorem r325_vanishes : (tab.r325.full K N tab).Vanishes bad value :=
  r325_ok.vanishes tab_ready (by decide +kernel)

theorem r326_vanishes : (tab.r326.full K N tab).Vanishes bad value :=
  r326_ok.vanishes tab_ready (by decide +kernel)

theorem r330_vanishes : (tab.r330.full K N tab).Vanishes bad value :=
  r330_ok.vanishes tab_ready (by decide +kernel)

theorem r344_vanishes : (tab.r344.full K N tab).Vanishes bad value :=
  r344_ok.vanishes tab_ready (by decide +kernel)

theorem r345_vanishes : (tab.r345.full K N tab).Vanishes bad value :=
  r345_ok.vanishes tab_ready (by decide +kernel)

theorem r346_vanishes : (tab.r346.full K N tab).Vanishes bad value :=
  r346_ok.vanishes tab_ready (by decide +kernel)

theorem r362_vanishes : (tab.r362.full K N tab).Vanishes bad value :=
  r362_ok.vanishes tab_ready (by decide +kernel)

theorem r363_vanishes : (tab.r363.full K N tab).Vanishes bad value :=
  r363_ok.vanishes tab_ready (by decide +kernel)

theorem r364_vanishes : (tab.r364.full K N tab).Vanishes bad value :=
  r364_ok.vanishes tab_ready (by decide +kernel)

theorem r365_vanishes : (tab.r365.full K N tab).Vanishes bad value :=
  r365_ok.vanishes tab_ready (by decide +kernel)

theorem r366_vanishes : (tab.r366.full K N tab).Vanishes bad value :=
  r366_ok.vanishes tab_ready (by decide +kernel)

theorem r367_vanishes : (tab.r367.full K N tab).Vanishes bad value :=
  r367_ok.vanishes tab_ready (by decide +kernel)

theorem r368_vanishes : (tab.r368.full K N tab).Vanishes bad value :=
  r368_ok.vanishes tab_ready (by decide +kernel)

theorem r369_vanishes : (tab.r369.full K N tab).Vanishes bad value :=
  r369_ok.vanishes tab_ready (by decide +kernel)

theorem r370_vanishes : (tab.r370.full K N tab).Vanishes bad value :=
  r370_ok.vanishes tab_ready (by decide +kernel)

theorem r371_vanishes : (tab.r371.full K N tab).Vanishes bad value :=
  r371_ok.vanishes tab_ready (by decide +kernel)

theorem r372_vanishes : (tab.r372.full K N tab).Vanishes bad value :=
  r372_ok.vanishes tab_ready (by decide +kernel)

theorem r373_vanishes : (tab.r373.full K N tab).Vanishes bad value :=
  r373_ok.vanishes tab_ready (by decide +kernel)

theorem r374_vanishes : (tab.r374.full K N tab).Vanishes bad value :=
  r374_ok.vanishes tab_ready (by decide +kernel)

theorem r375_vanishes : (tab.r375.full K N tab).Vanishes bad value :=
  r375_ok.vanishes tab_ready (by decide +kernel)

theorem r376_vanishes : (tab.r376.full K N tab).Vanishes bad value :=
  r376_ok.vanishes tab_ready (by decide +kernel)

theorem r377_vanishes : (tab.r377.full K N tab).Vanishes bad value :=
  r377_ok.vanishes tab_ready (by decide +kernel)

theorem r378_vanishes : (tab.r378.full K N tab).Vanishes bad value :=
  r378_ok.vanishes tab_ready (by decide +kernel)

theorem r379_vanishes : (tab.r379.full K N tab).Vanishes bad value :=
  r379_ok.vanishes tab_ready (by decide +kernel)

theorem r380_vanishes : (tab.r380.full K N tab).Vanishes bad value :=
  r380_ok.vanishes tab_ready (by decide +kernel)

theorem r381_vanishes : (tab.r381.full K N tab).Vanishes bad value :=
  r381_ok.vanishes tab_ready (by decide +kernel)

theorem r382_vanishes : (tab.r382.full K N tab).Vanishes bad value :=
  r382_ok.vanishes tab_ready (by decide +kernel)

theorem r383_vanishes : (tab.r383.full K N tab).Vanishes bad value :=
  r383_ok.vanishes tab_ready (by decide +kernel)

theorem r384_vanishes : (tab.r384.full K N tab).Vanishes bad value :=
  r384_ok.vanishes tab_ready (by decide +kernel)

theorem r385_vanishes : (tab.r385.full K N tab).Vanishes bad value :=
  r385_ok.vanishes tab_ready (by decide +kernel)

theorem r386_vanishes : (tab.r386.full K N tab).Vanishes bad value :=
  r386_ok.vanishes tab_ready (by decide +kernel)

theorem r396_vanishes : (tab.r396.full K N tab).Vanishes bad value :=
  r396_ok.vanishes tab_ready (by decide +kernel)

theorem r400_vanishes : (tab.r400.full K N tab).Vanishes bad value :=
  r400_ok.vanishes tab_ready (by decide +kernel)

theorem r401_vanishes : (tab.r401.full K N tab).Vanishes bad value :=
  r401_ok.vanishes tab_ready (by decide +kernel)

theorem r402_vanishes : (tab.r402.full K N tab).Vanishes bad value :=
  r402_ok.vanishes tab_ready (by decide +kernel)

theorem r403_vanishes : (tab.r403.full K N tab).Vanishes bad value :=
  r403_ok.vanishes tab_ready (by decide +kernel)

theorem r404_vanishes : (tab.r404.full K N tab).Vanishes bad value :=
  r404_ok.vanishes tab_ready (by decide +kernel)

theorem r405_vanishes : (tab.r405.full K N tab).Vanishes bad value :=
  r405_ok.vanishes tab_ready (by decide +kernel)

theorem r406_vanishes : (tab.r406.full K N tab).Vanishes bad value :=
  r406_ok.vanishes tab_ready (by decide +kernel)

theorem r407_vanishes : (tab.r407.full K N tab).Vanishes bad value :=
  r407_ok.vanishes tab_ready (by decide +kernel)

theorem r408_vanishes : (tab.r408.full K N tab).Vanishes bad value :=
  r408_ok.vanishes tab_ready (by decide +kernel)

theorem r409_vanishes : (tab.r409.full K N tab).Vanishes bad value :=
  r409_ok.vanishes tab_ready (by decide +kernel)

theorem r410_vanishes : (tab.r410.full K N tab).Vanishes bad value :=
  r410_ok.vanishes tab_ready (by decide +kernel)

theorem r411_vanishes : (tab.r411.full K N tab).Vanishes bad value :=
  r411_ok.vanishes tab_ready (by decide +kernel)

theorem r412_vanishes : (tab.r412.full K N tab).Vanishes bad value :=
  r412_ok.vanishes tab_ready (by decide +kernel)

theorem r413_vanishes : (tab.r413.full K N tab).Vanishes bad value :=
  r413_ok.vanishes tab_ready (by decide +kernel)

theorem r414_vanishes : (tab.r414.full K N tab).Vanishes bad value :=
  r414_ok.vanishes tab_ready (by decide +kernel)

theorem r415_vanishes : (tab.r415.full K N tab).Vanishes bad value :=
  r415_ok.vanishes tab_ready (by decide +kernel)

theorem r417_vanishes : (tab.r417.full K N tab).Vanishes bad value :=
  r417_ok.vanishes tab_ready (by decide +kernel)

theorem r418_vanishes : (tab.r418.full K N tab).Vanishes bad value :=
  r418_ok.vanishes tab_ready (by decide +kernel)

theorem r420_vanishes : (tab.r420.full K N tab).Vanishes bad value :=
  r420_ok.vanishes tab_ready (by decide +kernel)

theorem r421_vanishes : (tab.r421.full K N tab).Vanishes bad value :=
  r421_ok.vanishes tab_ready (by decide +kernel)

theorem r425_vanishes : (tab.r425.full K N tab).Vanishes bad value :=
  r425_ok.vanishes tab_ready (by decide +kernel)

theorem r437_vanishes : (tab.r437.full K N tab).Vanishes bad value :=
  r437_ok.vanishes tab_ready (by decide +kernel)

end QED.FourLoop.LoopB.NumB.System
