/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System4.Ready
public import QED.FourLoop.LoopC.NumC.System4.Cert2
public import QED.FourLoop.LoopC.NumC.System4.Rows0
public import QED.FourLoop.LoopC.NumC.System4.Rows1
public import QED.FourLoop.LoopC.NumC.System4.Rows3
public import QED.FourLoop.LoopC.NumC.System4.Rows4
public import QED.FourLoop.LoopC.NumC.System4.Rows5
public import QED.FourLoop.LoopC.NumC.System4.Rows6
public import QED.FourLoop.LoopC.NumC.System4.Rows7

/-!
# The relations of the certificates at `d = 4`, part 0

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopC.NumC.System4

variable {bad : Finset ℝ}

theorem d61_vanishes :
    (tab.d61.full K N tab).Vanishes bad value :=
  d61_ok.vanishes tab_ready (by decide +kernel)

theorem d71_vanishes :
    (tab.d71.full K N tab).Vanishes bad value :=
  d71_ok.vanishes tab_ready (by decide +kernel)

theorem d74_vanishes :
    (tab.d74.full K N tab).Vanishes bad value :=
  d74_ok.vanishes tab_ready (by decide +kernel)

theorem d84_vanishes :
    (tab.d84.full K N tab).Vanishes bad value :=
  d84_ok.vanishes tab_ready (by decide +kernel)

theorem d92_vanishes :
    (tab.d92.full K N tab).Vanishes bad value :=
  d92_ok.vanishes tab_ready (by decide +kernel)

theorem d107_vanishes :
    (tab.d107.full K N tab).Vanishes bad value :=
  d107_ok.vanishes tab_ready (by decide +kernel)

theorem d109_vanishes :
    (tab.d109.full K N tab).Vanishes bad value :=
  d109_ok.vanishes tab_ready (by decide +kernel)

theorem d110_vanishes :
    (tab.d110.full K N tab).Vanishes bad value :=
  d110_ok.vanishes tab_ready (by decide +kernel)

theorem d113_vanishes :
    (tab.d113.full K N tab).Vanishes bad value :=
  d113_ok.vanishes tab_ready (by decide +kernel)

theorem d114_vanishes :
    (tab.d114.full K N tab).Vanishes bad value :=
  d114_ok.vanishes tab_ready (by decide +kernel)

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

theorem d132_vanishes :
    (tab.d132.full K N tab).Vanishes bad value :=
  d132_ok.vanishes tab_ready (by decide +kernel)

theorem d137_vanishes :
    (tab.d137.full K N tab).Vanishes bad value :=
  d137_ok.vanishes tab_ready (by decide +kernel)

theorem d139_vanishes :
    (tab.d139.full K N tab).Vanishes bad value :=
  d139_ok.vanishes tab_ready (by decide +kernel)

theorem d144_vanishes :
    (tab.d144.full K N tab).Vanishes bad value :=
  d144_ok.vanishes tab_ready (by decide +kernel)

theorem d171_vanishes :
    (tab.d171.full K N tab).Vanishes bad value :=
  d171_ok.vanishes tab_ready (by decide +kernel)

theorem r11_vanishes :
    (tab.r11.full K N tab).Vanishes bad value :=
  r11_ok.vanishes tab_ready (by decide +kernel)

theorem r12_vanishes :
    (tab.r12.full K N tab).Vanishes bad value :=
  r12_ok.vanishes tab_ready (by decide +kernel)

theorem r29_vanishes :
    (tab.r29.full K N tab).Vanishes bad value :=
  r29_ok.vanishes tab_ready (by decide +kernel)

theorem r36_vanishes :
    (tab.r36.full K N tab).Vanishes bad value :=
  r36_ok.vanishes tab_ready (by decide +kernel)

theorem r37_vanishes :
    (tab.r37.full K N tab).Vanishes bad value :=
  r37_ok.vanishes tab_ready (by decide +kernel)

theorem r40_vanishes :
    (tab.r40.full K N tab).Vanishes bad value :=
  r40_ok.vanishes tab_ready (by decide +kernel)

theorem r41_vanishes :
    (tab.r41.full K N tab).Vanishes bad value :=
  r41_ok.vanishes tab_ready (by decide +kernel)

theorem r43_vanishes :
    (tab.r43.full K N tab).Vanishes bad value :=
  r43_ok.vanishes tab_ready (by decide +kernel)

theorem r56_vanishes :
    (tab.r56.full K N tab).Vanishes bad value :=
  r56_ok.vanishes tab_ready (by decide +kernel)

theorem r57_vanishes :
    (tab.r57.full K N tab).Vanishes bad value :=
  r57_ok.vanishes tab_ready (by decide +kernel)

theorem r59_vanishes :
    (tab.r59.full K N tab).Vanishes bad value :=
  r59_ok.vanishes tab_ready (by decide +kernel)

theorem r69_vanishes :
    (tab.r69.full K N tab).Vanishes bad value :=
  r69_ok.vanishes tab_ready (by decide +kernel)

theorem r75_vanishes :
    (tab.r75.full K N tab).Vanishes bad value :=
  r75_ok.vanishes tab_ready (by decide +kernel)

theorem r83_vanishes :
    (tab.r83.full K N tab).Vanishes bad value :=
  r83_ok.vanishes tab_ready (by decide +kernel)

theorem r98_vanishes :
    (tab.r98.full K N tab).Vanishes bad value :=
  r98_ok.vanishes tab_ready (by decide +kernel)

theorem r99_vanishes :
    (tab.r99.full K N tab).Vanishes bad value :=
  r99_ok.vanishes tab_ready (by decide +kernel)

theorem r100_vanishes :
    (tab.r100.full K N tab).Vanishes bad value :=
  r100_ok.vanishes tab_ready (by decide +kernel)

theorem r106_vanishes :
    (tab.r106.full K N tab).Vanishes bad value :=
  r106_ok.vanishes tab_ready (by decide +kernel)

theorem r151_vanishes :
    (tab.r151.full K N tab).Vanishes bad value :=
  r151_ok.vanishes tab_ready (by decide +kernel)

theorem r152_vanishes :
    (tab.r152.full K N tab).Vanishes bad value :=
  r152_ok.vanishes tab_ready (by decide +kernel)

theorem r179_vanishes :
    (tab.r179.full K N tab).Vanishes bad value :=
  r179_ok.vanishes tab_ready (by decide +kernel)

theorem r180_vanishes :
    (tab.r180.full K N tab).Vanishes bad value :=
  r180_ok.vanishes tab_ready (by decide +kernel)

theorem r190_vanishes :
    (tab.r190.full K N tab).Vanishes bad value :=
  r190_ok.vanishes tab_ready (by decide +kernel)

theorem r191_vanishes :
    (tab.r191.full K N tab).Vanishes bad value :=
  r191_ok.vanishes tab_ready (by decide +kernel)

theorem r192_vanishes :
    (tab.r192.full K N tab).Vanishes bad value :=
  r192_ok.vanishes tab_ready (by decide +kernel)

theorem r1057_vanishes :
    (tab.r1057.full K N tab).Vanishes bad value :=
  r1057_ok.vanishes tab_ready (by decide +kernel)

theorem r3009_vanishes :
    (tab.r3009.full K N tab).Vanishes bad value :=
  r3009_ok.vanishes tab_ready (by decide +kernel)

theorem r3011_vanishes :
    (tab.r3011.full K N tab).Vanishes bad value :=
  r3011_ok.vanishes tab_ready (by decide +kernel)

theorem r3043_vanishes :
    (tab.r3043.full K N tab).Vanishes bad value :=
  r3043_ok.vanishes tab_ready (by decide +kernel)

theorem r3059_vanishes :
    (tab.r3059.full K N tab).Vanishes bad value :=
  r3059_ok.vanishes tab_ready (by decide +kernel)

theorem r3063_vanishes :
    (tab.r3063.full K N tab).Vanishes bad value :=
  r3063_ok.vanishes tab_ready (by decide +kernel)

theorem r3101_vanishes :
    (tab.r3101.full K N tab).Vanishes bad value :=
  r3101_ok.vanishes tab_ready (by decide +kernel)

theorem r4180_vanishes :
    (tab.r4180.full K N tab).Vanishes bad value :=
  r4180_ok.vanishes tab_ready (by decide +kernel)

theorem r4452_vanishes :
    (tab.r4452.full K N tab).Vanishes bad value :=
  r4452_ok.vanishes tab_ready (by decide +kernel)

theorem r4459_vanishes :
    (tab.r4459.full K N tab).Vanishes bad value :=
  r4459_ok.vanishes tab_ready (by decide +kernel)

theorem r4467_vanishes :
    (tab.r4467.full K N tab).Vanishes bad value :=
  r4467_ok.vanishes tab_ready (by decide +kernel)

theorem r4473_vanishes :
    (tab.r4473.full K N tab).Vanishes bad value :=
  r4473_ok.vanishes tab_ready (by decide +kernel)

theorem r4481_vanishes :
    (tab.r4481.full K N tab).Vanishes bad value :=
  r4481_ok.vanishes tab_ready (by decide +kernel)

theorem r4486_vanishes :
    (tab.r4486.full K N tab).Vanishes bad value :=
  r4486_ok.vanishes tab_ready (by decide +kernel)

theorem r4487_vanishes :
    (tab.r4487.full K N tab).Vanishes bad value :=
  r4487_ok.vanishes tab_ready (by decide +kernel)

theorem r4489_vanishes :
    (tab.r4489.full K N tab).Vanishes bad value :=
  r4489_ok.vanishes tab_ready (by decide +kernel)

theorem r4490_vanishes :
    (tab.r4490.full K N tab).Vanishes bad value :=
  r4490_ok.vanishes tab_ready (by decide +kernel)

theorem r4491_vanishes :
    (tab.r4491.full K N tab).Vanishes bad value :=
  r4491_ok.vanishes tab_ready (by decide +kernel)

theorem r4494_vanishes :
    (tab.r4494.full K N tab).Vanishes bad value :=
  r4494_ok.vanishes tab_ready (by decide +kernel)

theorem r4495_vanishes :
    (tab.r4495.full K N tab).Vanishes bad value :=
  r4495_ok.vanishes tab_ready (by decide +kernel)

theorem r4496_vanishes :
    (tab.r4496.full K N tab).Vanishes bad value :=
  r4496_ok.vanishes tab_ready (by decide +kernel)

theorem r4497_vanishes :
    (tab.r4497.full K N tab).Vanishes bad value :=
  r4497_ok.vanishes tab_ready (by decide +kernel)

theorem r4500_vanishes :
    (tab.r4500.full K N tab).Vanishes bad value :=
  r4500_ok.vanishes tab_ready (by decide +kernel)

theorem r4505_vanishes :
    (tab.r4505.full K N tab).Vanishes bad value :=
  r4505_ok.vanishes tab_ready (by decide +kernel)

theorem r4510_vanishes :
    (tab.r4510.full K N tab).Vanishes bad value :=
  r4510_ok.vanishes tab_ready (by decide +kernel)

theorem r4511_vanishes :
    (tab.r4511.full K N tab).Vanishes bad value :=
  r4511_ok.vanishes tab_ready (by decide +kernel)

theorem r4518_vanishes :
    (tab.r4518.full K N tab).Vanishes bad value :=
  r4518_ok.vanishes tab_ready (by decide +kernel)

theorem r4521_vanishes :
    (tab.r4521.full K N tab).Vanishes bad value :=
  r4521_ok.vanishes tab_ready (by decide +kernel)

theorem r4531_vanishes :
    (tab.r4531.full K N tab).Vanishes bad value :=
  r4531_ok.vanishes tab_ready (by decide +kernel)

theorem r4534_vanishes :
    (tab.r4534.full K N tab).Vanishes bad value :=
  r4534_ok.vanishes tab_ready (by decide +kernel)

theorem x702_vanishes :
    (tab.x702.full K N tab).Vanishes bad value :=
  x702_ok.vanishes tab_ready (by decide +kernel)

theorem x703_vanishes :
    (tab.x703.full K N tab).Vanishes bad value :=
  x703_ok.vanishes tab_ready (by decide +kernel)

theorem x704_vanishes :
    (tab.x704.full K N tab).Vanishes bad value :=
  x704_ok.vanishes tab_ready (by decide +kernel)

theorem x705_vanishes :
    (tab.x705.full K N tab).Vanishes bad value :=
  x705_ok.vanishes tab_ready (by decide +kernel)

theorem x706_vanishes :
    (tab.x706.full K N tab).Vanishes bad value :=
  x706_ok.vanishes tab_ready (by decide +kernel)

theorem x708_vanishes :
    (tab.x708.full K N tab).Vanishes bad value :=
  x708_ok.vanishes tab_ready (by decide +kernel)

theorem x710_vanishes :
    (tab.x710.full K N tab).Vanishes bad value :=
  x710_ok.vanishes tab_ready (by decide +kernel)

theorem x711_vanishes :
    (tab.x711.full K N tab).Vanishes bad value :=
  x711_ok.vanishes tab_ready (by decide +kernel)

theorem x712_vanishes :
    (tab.x712.full K N tab).Vanishes bad value :=
  x712_ok.vanishes tab_ready (by decide +kernel)

theorem x713_vanishes :
    (tab.x713.full K N tab).Vanishes bad value :=
  x713_ok.vanishes tab_ready (by decide +kernel)

theorem x714_vanishes :
    (tab.x714.full K N tab).Vanishes bad value :=
  x714_ok.vanishes tab_ready (by decide +kernel)

theorem x715_vanishes :
    (tab.x715.full K N tab).Vanishes bad value :=
  x715_ok.vanishes tab_ready (by decide +kernel)

theorem x716_vanishes :
    (tab.x716.full K N tab).Vanishes bad value :=
  x716_ok.vanishes tab_ready (by decide +kernel)

theorem x717_vanishes :
    (tab.x717.full K N tab).Vanishes bad value :=
  x717_ok.vanishes tab_ready (by decide +kernel)

theorem x718_vanishes :
    (tab.x718.full K N tab).Vanishes bad value :=
  x718_ok.vanishes tab_ready (by decide +kernel)

theorem x720_vanishes :
    (tab.x720.full K N tab).Vanishes bad value :=
  x720_ok.vanishes tab_ready (by decide +kernel)

theorem x722_vanishes :
    (tab.x722.full K N tab).Vanishes bad value :=
  x722_ok.vanishes tab_ready (by decide +kernel)

theorem x723_vanishes :
    (tab.x723.full K N tab).Vanishes bad value :=
  x723_ok.vanishes tab_ready (by decide +kernel)

theorem x724_vanishes :
    (tab.x724.full K N tab).Vanishes bad value :=
  x724_ok.vanishes tab_ready (by decide +kernel)

theorem x709_vanishes :
    (big.x709.full K N big).Vanishes bad value :=
  x709_ok.vanishes big_ready (by decide +kernel)

theorem x721_vanishes :
    (big.x721.full K N big).Vanishes bad value :=
  x721_ok.vanishes big_ready (by decide +kernel)

theorem x725_vanishes :
    (big.x725.full K N big).Vanishes bad value :=
  x725_ok.vanishes big_ready (by decide +kernel)

theorem x726_vanishes :
    (big.x726.full K N big).Vanishes bad value :=
  x726_ok.vanishes big_ready (by decide +kernel)

theorem r3001_vanishes :
    (top.r3001.full K N top).Vanishes bad value :=
  r3001_ok.vanishes top_ready (by decide +kernel)

theorem x719_vanishes :
    (top.x719.full K N top).Vanishes bad value :=
  x719_ok.vanishes top_ready (by decide +kernel)

theorem r1484_vanishes :
    (add.r1484.full K N add).Vanishes bad value :=
  r1484_ok.vanishes add_ready (by decide +kernel)

theorem r2906_vanishes :
    (add.r2906.full K N add).Vanishes bad value :=
  r2906_ok.vanishes add_ready (by decide +kernel)

theorem r4266_vanishes :
    (add.r4266.full K N add).Vanishes bad value :=
  r4266_ok.vanishes add_ready (by decide +kernel)

theorem r4462_vanishes :
    (add.r4462.full K N add).Vanishes bad value :=
  r4462_ok.vanishes add_ready (by decide +kernel)

theorem r4465_vanishes :
    (add.r4465.full K N add).Vanishes bad value :=
  r4465_ok.vanishes add_ready (by decide +kernel)

theorem r4468_vanishes :
    (add.r4468.full K N add).Vanishes bad value :=
  r4468_ok.vanishes add_ready (by decide +kernel)

theorem r4501_vanishes :
    (add.r4501.full K N add).Vanishes bad value :=
  r4501_ok.vanishes add_ready (by decide +kernel)

theorem x707_vanishes :
    (add.x707.full K N add).Vanishes bad value :=
  x707_ok.vanishes add_ready (by decide +kernel)

end QED.FourLoop.LoopC.NumC.System4
