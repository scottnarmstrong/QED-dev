/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System.Ready
public import QED.FourLoop.LoopC.NumC.System.Rows18
public import QED.FourLoop.LoopC.NumC.System.Rows19
public import QED.FourLoop.LoopC.NumC.System.Rows20
public import QED.FourLoop.LoopC.NumC.System.Rows21

/-!
# The relations of the certificates at `d = 4`, part 8

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopC.NumC.System

variable {bad : Finset ℝ}

theorem r3974_vanishes :
    (tab.r3974.full K N tab).Vanishes bad value :=
  r3974_ok.vanishes tab_ready (by decide +kernel)

theorem r3975_vanishes :
    (tab.r3975.full K N tab).Vanishes bad value :=
  r3975_ok.vanishes tab_ready (by decide +kernel)

theorem r3976_vanishes :
    (tab.r3976.full K N tab).Vanishes bad value :=
  r3976_ok.vanishes tab_ready (by decide +kernel)

theorem r3978_vanishes :
    (tab.r3978.full K N tab).Vanishes bad value :=
  r3978_ok.vanishes tab_ready (by decide +kernel)

theorem r3980_vanishes :
    (tab.r3980.full K N tab).Vanishes bad value :=
  r3980_ok.vanishes tab_ready (by decide +kernel)

theorem r3981_vanishes :
    (tab.r3981.full K N tab).Vanishes bad value :=
  r3981_ok.vanishes tab_ready (by decide +kernel)

theorem r4006_vanishes :
    (tab.r4006.full K N tab).Vanishes bad value :=
  r4006_ok.vanishes tab_ready (by decide +kernel)

theorem r4008_vanishes :
    (tab.r4008.full K N tab).Vanishes bad value :=
  r4008_ok.vanishes tab_ready (by decide +kernel)

theorem r4009_vanishes :
    (tab.r4009.full K N tab).Vanishes bad value :=
  r4009_ok.vanishes tab_ready (by decide +kernel)

theorem r4010_vanishes :
    (tab.r4010.full K N tab).Vanishes bad value :=
  r4010_ok.vanishes tab_ready (by decide +kernel)

theorem r4024_vanishes :
    (tab.r4024.full K N tab).Vanishes bad value :=
  r4024_ok.vanishes tab_ready (by decide +kernel)

theorem r4025_vanishes :
    (tab.r4025.full K N tab).Vanishes bad value :=
  r4025_ok.vanishes tab_ready (by decide +kernel)

theorem r4026_vanishes :
    (tab.r4026.full K N tab).Vanishes bad value :=
  r4026_ok.vanishes tab_ready (by decide +kernel)

theorem r4027_vanishes :
    (tab.r4027.full K N tab).Vanishes bad value :=
  r4027_ok.vanishes tab_ready (by decide +kernel)

theorem r4028_vanishes :
    (tab.r4028.full K N tab).Vanishes bad value :=
  r4028_ok.vanishes tab_ready (by decide +kernel)

theorem r4030_vanishes :
    (tab.r4030.full K N tab).Vanishes bad value :=
  r4030_ok.vanishes tab_ready (by decide +kernel)

theorem r4032_vanishes :
    (tab.r4032.full K N tab).Vanishes bad value :=
  r4032_ok.vanishes tab_ready (by decide +kernel)

theorem r4033_vanishes :
    (tab.r4033.full K N tab).Vanishes bad value :=
  r4033_ok.vanishes tab_ready (by decide +kernel)

theorem r4035_vanishes :
    (tab.r4035.full K N tab).Vanishes bad value :=
  r4035_ok.vanishes tab_ready (by decide +kernel)

theorem r4036_vanishes :
    (tab.r4036.full K N tab).Vanishes bad value :=
  r4036_ok.vanishes tab_ready (by decide +kernel)

theorem r4038_vanishes :
    (tab.r4038.full K N tab).Vanishes bad value :=
  r4038_ok.vanishes tab_ready (by decide +kernel)

theorem r4041_vanishes :
    (tab.r4041.full K N tab).Vanishes bad value :=
  r4041_ok.vanishes tab_ready (by decide +kernel)

theorem r4042_vanishes :
    (tab.r4042.full K N tab).Vanishes bad value :=
  r4042_ok.vanishes tab_ready (by decide +kernel)

theorem r4046_vanishes :
    (tab.r4046.full K N tab).Vanishes bad value :=
  r4046_ok.vanishes tab_ready (by decide +kernel)

theorem r4048_vanishes :
    (tab.r4048.full K N tab).Vanishes bad value :=
  r4048_ok.vanishes tab_ready (by decide +kernel)

theorem r4051_vanishes :
    (tab.r4051.full K N tab).Vanishes bad value :=
  r4051_ok.vanishes tab_ready (by decide +kernel)

theorem r4052_vanishes :
    (tab.r4052.full K N tab).Vanishes bad value :=
  r4052_ok.vanishes tab_ready (by decide +kernel)

theorem r4053_vanishes :
    (tab.r4053.full K N tab).Vanishes bad value :=
  r4053_ok.vanishes tab_ready (by decide +kernel)

theorem r4054_vanishes :
    (tab.r4054.full K N tab).Vanishes bad value :=
  r4054_ok.vanishes tab_ready (by decide +kernel)

theorem r4058_vanishes :
    (tab.r4058.full K N tab).Vanishes bad value :=
  r4058_ok.vanishes tab_ready (by decide +kernel)

theorem r4063_vanishes :
    (tab.r4063.full K N tab).Vanishes bad value :=
  r4063_ok.vanishes tab_ready (by decide +kernel)

theorem r4083_vanishes :
    (tab.r4083.full K N tab).Vanishes bad value :=
  r4083_ok.vanishes tab_ready (by decide +kernel)

theorem r4084_vanishes :
    (tab.r4084.full K N tab).Vanishes bad value :=
  r4084_ok.vanishes tab_ready (by decide +kernel)

theorem r4085_vanishes :
    (tab.r4085.full K N tab).Vanishes bad value :=
  r4085_ok.vanishes tab_ready (by decide +kernel)

theorem r4088_vanishes :
    (tab.r4088.full K N tab).Vanishes bad value :=
  r4088_ok.vanishes tab_ready (by decide +kernel)

theorem r4089_vanishes :
    (tab.r4089.full K N tab).Vanishes bad value :=
  r4089_ok.vanishes tab_ready (by decide +kernel)

theorem r4090_vanishes :
    (tab.r4090.full K N tab).Vanishes bad value :=
  r4090_ok.vanishes tab_ready (by decide +kernel)

theorem r4099_vanishes :
    (tab.r4099.full K N tab).Vanishes bad value :=
  r4099_ok.vanishes tab_ready (by decide +kernel)

theorem r4131_vanishes :
    (tab.r4131.full K N tab).Vanishes bad value :=
  r4131_ok.vanishes tab_ready (by decide +kernel)

theorem r4134_vanishes :
    (tab.r4134.full K N tab).Vanishes bad value :=
  r4134_ok.vanishes tab_ready (by decide +kernel)

theorem r4152_vanishes :
    (tab.r4152.full K N tab).Vanishes bad value :=
  r4152_ok.vanishes tab_ready (by decide +kernel)

theorem r4154_vanishes :
    (tab.r4154.full K N tab).Vanishes bad value :=
  r4154_ok.vanishes tab_ready (by decide +kernel)

theorem r4158_vanishes :
    (tab.r4158.full K N tab).Vanishes bad value :=
  r4158_ok.vanishes tab_ready (by decide +kernel)

theorem r4159_vanishes :
    (tab.r4159.full K N tab).Vanishes bad value :=
  r4159_ok.vanishes tab_ready (by decide +kernel)

theorem r4160_vanishes :
    (tab.r4160.full K N tab).Vanishes bad value :=
  r4160_ok.vanishes tab_ready (by decide +kernel)

theorem r4161_vanishes :
    (tab.r4161.full K N tab).Vanishes bad value :=
  r4161_ok.vanishes tab_ready (by decide +kernel)

theorem r4162_vanishes :
    (tab.r4162.full K N tab).Vanishes bad value :=
  r4162_ok.vanishes tab_ready (by decide +kernel)

theorem r4168_vanishes :
    (tab.r4168.full K N tab).Vanishes bad value :=
  r4168_ok.vanishes tab_ready (by decide +kernel)

theorem r4169_vanishes :
    (tab.r4169.full K N tab).Vanishes bad value :=
  r4169_ok.vanishes tab_ready (by decide +kernel)

theorem r4170_vanishes :
    (tab.r4170.full K N tab).Vanishes bad value :=
  r4170_ok.vanishes tab_ready (by decide +kernel)

theorem r4186_vanishes :
    (tab.r4186.full K N tab).Vanishes bad value :=
  r4186_ok.vanishes tab_ready (by decide +kernel)

theorem r4187_vanishes :
    (tab.r4187.full K N tab).Vanishes bad value :=
  r4187_ok.vanishes tab_ready (by decide +kernel)

theorem r4197_vanishes :
    (tab.r4197.full K N tab).Vanishes bad value :=
  r4197_ok.vanishes tab_ready (by decide +kernel)

theorem r4198_vanishes :
    (tab.r4198.full K N tab).Vanishes bad value :=
  r4198_ok.vanishes tab_ready (by decide +kernel)

theorem r4199_vanishes :
    (tab.r4199.full K N tab).Vanishes bad value :=
  r4199_ok.vanishes tab_ready (by decide +kernel)

theorem r4200_vanishes :
    (tab.r4200.full K N tab).Vanishes bad value :=
  r4200_ok.vanishes tab_ready (by decide +kernel)

theorem r4206_vanishes :
    (tab.r4206.full K N tab).Vanishes bad value :=
  r4206_ok.vanishes tab_ready (by decide +kernel)

theorem r4207_vanishes :
    (tab.r4207.full K N tab).Vanishes bad value :=
  r4207_ok.vanishes tab_ready (by decide +kernel)

theorem r4208_vanishes :
    (tab.r4208.full K N tab).Vanishes bad value :=
  r4208_ok.vanishes tab_ready (by decide +kernel)

theorem r4209_vanishes :
    (tab.r4209.full K N tab).Vanishes bad value :=
  r4209_ok.vanishes tab_ready (by decide +kernel)

theorem r4210_vanishes :
    (tab.r4210.full K N tab).Vanishes bad value :=
  r4210_ok.vanishes tab_ready (by decide +kernel)

theorem r4211_vanishes :
    (tab.r4211.full K N tab).Vanishes bad value :=
  r4211_ok.vanishes tab_ready (by decide +kernel)

theorem r4221_vanishes :
    (tab.r4221.full K N tab).Vanishes bad value :=
  r4221_ok.vanishes tab_ready (by decide +kernel)

theorem r4222_vanishes :
    (tab.r4222.full K N tab).Vanishes bad value :=
  r4222_ok.vanishes tab_ready (by decide +kernel)

theorem r4224_vanishes :
    (tab.r4224.full K N tab).Vanishes bad value :=
  r4224_ok.vanishes tab_ready (by decide +kernel)

theorem r4225_vanishes :
    (tab.r4225.full K N tab).Vanishes bad value :=
  r4225_ok.vanishes tab_ready (by decide +kernel)

theorem r4226_vanishes :
    (tab.r4226.full K N tab).Vanishes bad value :=
  r4226_ok.vanishes tab_ready (by decide +kernel)

theorem r4250_vanishes :
    (tab.r4250.full K N tab).Vanishes bad value :=
  r4250_ok.vanishes tab_ready (by decide +kernel)

theorem r4251_vanishes :
    (tab.r4251.full K N tab).Vanishes bad value :=
  r4251_ok.vanishes tab_ready (by decide +kernel)

theorem r4256_vanishes :
    (tab.r4256.full K N tab).Vanishes bad value :=
  r4256_ok.vanishes tab_ready (by decide +kernel)

theorem r4257_vanishes :
    (tab.r4257.full K N tab).Vanishes bad value :=
  r4257_ok.vanishes tab_ready (by decide +kernel)

theorem r4259_vanishes :
    (tab.r4259.full K N tab).Vanishes bad value :=
  r4259_ok.vanishes tab_ready (by decide +kernel)

theorem r4260_vanishes :
    (tab.r4260.full K N tab).Vanishes bad value :=
  r4260_ok.vanishes tab_ready (by decide +kernel)

theorem x0_vanishes :
    (tab.x0.full K N tab).Vanishes bad value :=
  x0_ok.vanishes tab_ready (by decide +kernel)

theorem x1_vanishes :
    (tab.x1.full K N tab).Vanishes bad value :=
  x1_ok.vanishes tab_ready (by decide +kernel)

theorem x2_vanishes :
    (tab.x2.full K N tab).Vanishes bad value :=
  x2_ok.vanishes tab_ready (by decide +kernel)

theorem x3_vanishes :
    (tab.x3.full K N tab).Vanishes bad value :=
  x3_ok.vanishes tab_ready (by decide +kernel)

theorem x4_vanishes :
    (tab.x4.full K N tab).Vanishes bad value :=
  x4_ok.vanishes tab_ready (by decide +kernel)

theorem x5_vanishes :
    (tab.x5.full K N tab).Vanishes bad value :=
  x5_ok.vanishes tab_ready (by decide +kernel)

theorem x6_vanishes :
    (tab.x6.full K N tab).Vanishes bad value :=
  x6_ok.vanishes tab_ready (by decide +kernel)

theorem x7_vanishes :
    (tab.x7.full K N tab).Vanishes bad value :=
  x7_ok.vanishes tab_ready (by decide +kernel)

theorem x8_vanishes :
    (tab.x8.full K N tab).Vanishes bad value :=
  x8_ok.vanishes tab_ready (by decide +kernel)

theorem x9_vanishes :
    (tab.x9.full K N tab).Vanishes bad value :=
  x9_ok.vanishes tab_ready (by decide +kernel)

theorem x10_vanishes :
    (tab.x10.full K N tab).Vanishes bad value :=
  x10_ok.vanishes tab_ready (by decide +kernel)

theorem x11_vanishes :
    (tab.x11.full K N tab).Vanishes bad value :=
  x11_ok.vanishes tab_ready (by decide +kernel)

theorem r506_vanishes :
    (big.r506.full K N big).Vanishes bad value :=
  r506_ok.vanishes big_ready (by decide +kernel)

theorem r504_vanishes :
    (top.r504.full K N top).Vanishes bad value :=
  r504_ok.vanishes top_ready (by decide +kernel)

end QED.FourLoop.LoopC.NumC.System
