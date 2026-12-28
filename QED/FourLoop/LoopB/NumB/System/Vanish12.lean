/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.Ready
public import QED.FourLoop.LoopB.NumB.System.Cert42
public import QED.FourLoop.LoopB.NumB.System.Cert45
public import QED.FourLoop.LoopB.NumB.System.Cert47
public import QED.FourLoop.LoopB.NumB.System.Cert49
public import QED.FourLoop.LoopB.NumB.System.Rows32
public import QED.FourLoop.LoopB.NumB.System.Rows33
public import QED.FourLoop.LoopB.NumB.System.Rows34
public import QED.FourLoop.LoopB.NumB.System.Rows35
public import QED.FourLoop.LoopB.NumB.System.Rows36
public import QED.FourLoop.LoopB.NumB.System.Rows37
public import QED.FourLoop.LoopB.NumB.System.Rows38
public import QED.FourLoop.LoopB.NumB.System.Rows39
public import QED.FourLoop.LoopB.NumB.System.Rows40
public import QED.FourLoop.LoopB.NumB.System.Rows41
public import QED.FourLoop.LoopB.NumB.System.Rows43
public import QED.FourLoop.LoopB.NumB.System.Rows44
public import QED.FourLoop.LoopB.NumB.System.Rows46
public import QED.FourLoop.LoopB.NumB.System.Rows48
public import QED.FourLoop.LoopB.NumB.System.Rows50
public import QED.FourLoop.LoopB.NumB.System.Rows51
public import QED.FourLoop.LoopB.NumB.System.Rows52

/-!
# The relations of the certificates at `d = 4`, part 12

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopB.NumB.System

variable {bad : Finset ℝ}

theorem r551_vanishes : (tab.r551.full K N tab).Vanishes bad value :=
  r551_ok.vanishes tab_ready (by decide +kernel)

theorem r560_vanishes : (tab.r560.full K N tab).Vanishes bad value :=
  r560_ok.vanishes tab_ready (by decide +kernel)

theorem r566_vanishes : (tab.r566.full K N tab).Vanishes bad value :=
  r566_ok.vanishes tab_ready (by decide +kernel)

theorem r568_vanishes : (tab.r568.full K N tab).Vanishes bad value :=
  r568_ok.vanishes tab_ready (by decide +kernel)

theorem r584_vanishes : (tab.r584.full K N tab).Vanishes bad value :=
  r584_ok.vanishes tab_add_ready (by decide +kernel)

theorem r667_vanishes : (tab.r667.full K N tab).Vanishes bad value :=
  r667_ok.vanishes tab_add_ready (by decide +kernel)

theorem r682_vanishes : (tab.r682.full K N tab).Vanishes bad value :=
  r682_ok.vanishes tab_ready (by decide +kernel)

theorem r685_vanishes : (tab.r685.full K N tab).Vanishes bad value :=
  r685_ok.vanishes tab_ready (by decide +kernel)

theorem r807_vanishes : (tab.r807.full K N tab).Vanishes bad value :=
  r807_ok.vanishes tab_ready (by decide +kernel)

theorem r837_vanishes : (tab.r837.full K N tab).Vanishes bad value :=
  r837_ok.vanishes tab_ready (by decide +kernel)

theorem r935_vanishes : (tab.r935.full K N tab).Vanishes bad value :=
  r935_ok.vanishes tab_add_ready (by decide +kernel)

theorem r960_vanishes : (tab.r960.full K N tab).Vanishes bad value :=
  r960_ok.vanishes tab_add_ready (by decide +kernel)

theorem r1065_vanishes : (tab.r1065.full K N tab).Vanishes bad value :=
  r1065_ok.vanishes tab_add_ready (by decide +kernel)

theorem r1111_vanishes : (tab.r1111.full K N tab).Vanishes bad value :=
  r1111_ok.vanishes tab_ready (by decide +kernel)

theorem r1462_vanishes : (tab.r1462.full K N tab).Vanishes bad value :=
  r1462_ok.vanishes tab_ready (by decide +kernel)

theorem r1683_vanishes : (tab.r1683.full K N tab).Vanishes bad value :=
  r1683_ok.vanishes tab_add_ready (by decide +kernel)

theorem r2066_vanishes : (tab.r2066.full K N tab).Vanishes bad value :=
  r2066_ok.vanishes tab_ready (by decide +kernel)

theorem r2073_vanishes : (tab.r2073.full K N tab).Vanishes bad value :=
  r2073_ok.vanishes tab_ready (by decide +kernel)

theorem r2101_vanishes : (tab.r2101.full K N tab).Vanishes bad value :=
  r2101_ok.vanishes tab_ready (by decide +kernel)

theorem r2103_vanishes : (tab.r2103.full K N tab).Vanishes bad value :=
  r2103_ok.vanishes tab_add_ready (by decide +kernel)

theorem r2299_vanishes : (tab.r2299.full K N tab).Vanishes bad value :=
  r2299_ok.vanishes tab_ready (by decide +kernel)

theorem r2302_vanishes : (tab.r2302.full K N tab).Vanishes bad value :=
  r2302_ok.vanishes tab_ready (by decide +kernel)

theorem r2768_vanishes : (tab.r2768.full K N tab).Vanishes bad value :=
  r2768_ok.vanishes tab_ready (by decide +kernel)

theorem r2809_vanishes : (tab.r2809.full K N tab).Vanishes bad value :=
  r2809_ok.vanishes tab_ready (by decide +kernel)

theorem r3202_vanishes : (tab.r3202.full K N tab).Vanishes bad value :=
  r3202_ok.vanishes tab_ready (by decide +kernel)

theorem r3447_vanishes : (tab.r3447.full K N tab).Vanishes bad value :=
  r3447_ok.vanishes tab_add_ready (by decide +kernel)

theorem r3612_vanishes : (tab.r3612.full K N tab).Vanishes bad value :=
  r3612_ok.vanishes tab_ready (by decide +kernel)

theorem r3618_vanishes : (tab.r3618.full K N tab).Vanishes bad value :=
  r3618_ok.vanishes tab_add_ready (by decide +kernel)

theorem r3695_vanishes : (tab.r3695.full K N tab).Vanishes bad value :=
  r3695_ok.vanishes tab_ready (by decide +kernel)

theorem r3713_vanishes : (tab.r3713.full K N tab).Vanishes bad value :=
  r3713_ok.vanishes tab_ready (by decide +kernel)

theorem r3809_vanishes : (tab.r3809.full K N tab).Vanishes bad value :=
  r3809_ok.vanishes tab_ready (by decide +kernel)

theorem x232_vanishes : (tab.x232.full K N tab).Vanishes bad value :=
  x232_ok.vanishes tab_ready (by decide +kernel)

theorem x233_vanishes : (tab.x233.full K N tab).Vanishes bad value :=
  x233_ok.vanishes tab_add_ready (by decide +kernel)

theorem x234_vanishes : (tab.x234.full K N tab).Vanishes bad value :=
  x234_ok.vanishes tab_add_ready (by decide +kernel)

theorem x235_vanishes : (tab.x235.full K N tab).Vanishes bad value :=
  x235_ok.vanishes tab_add_ready (by decide +kernel)

theorem x236_vanishes : (tab.x236.full K N tab).Vanishes bad value :=
  x236_ok.vanishes tab_add_ready (by decide +kernel)

theorem x237_vanishes : (tab.x237.full K N tab).Vanishes bad value :=
  x237_ok.vanishes tab_ready (by decide +kernel)

theorem x239_vanishes : (tab.x239.full K N tab).Vanishes bad value :=
  x239_ok.vanishes tab_ready (by decide +kernel)

theorem x240_vanishes : (tab.x240.full K N tab).Vanishes bad value :=
  x240_ok.vanishes tab_add_ready (by decide +kernel)

theorem x241_vanishes : (tab.x241.full K N tab).Vanishes bad value :=
  x241_ok.vanishes tab_ready (by decide +kernel)

theorem x242_vanishes : (tab.x242.full K N tab).Vanishes bad value :=
  x242_ok.vanishes tab_ready (by decide +kernel)

theorem x243_vanishes : (tab.x243.full K N tab).Vanishes bad value :=
  x243_ok.vanishes tab_ready (by decide +kernel)

theorem x245_vanishes : (tab.x245.full K N tab).Vanishes bad value :=
  x245_ok.vanishes tab_ready (by decide +kernel)

theorem x246_vanishes : (tab.x246.full K N tab).Vanishes bad value :=
  x246_ok.vanishes tab_ready (by decide +kernel)

theorem x247_vanishes : (tab.x247.full K N tab).Vanishes bad value :=
  x247_ok.vanishes tab_ready (by decide +kernel)

theorem x248_vanishes : (tab.x248.full K N tab).Vanishes bad value :=
  x248_ok.vanishes tab_ready (by decide +kernel)

theorem x250_vanishes : (tab.x250.full K N tab).Vanishes bad value :=
  x250_ok.vanishes tab_ready (by decide +kernel)

theorem x251_vanishes : (tab.x251.full K N tab).Vanishes bad value :=
  x251_ok.vanishes tab_add_ready (by decide +kernel)

theorem x252_vanishes : (tab.x252.full K N tab).Vanishes bad value :=
  x252_ok.vanishes tab_add_ready (by decide +kernel)

theorem x253_vanishes : (tab.x253.full K N tab).Vanishes bad value :=
  x253_ok.vanishes tab_ready (by decide +kernel)

theorem r1502_vanishes : (big.r1502.full K N big).Vanishes bad value :=
  r1502_ok.vanishes big_ready (by decide +kernel)

theorem r1788_vanishes : (big.r1788.full K N big).Vanishes bad value :=
  r1788_ok.vanishes big_add_ready (by decide +kernel)

theorem r2555_vanishes : (big.r2555.full K N big).Vanishes bad value :=
  r2555_ok.vanishes big_ready (by decide +kernel)

theorem r3485_vanishes : (big.r3485.full K N big).Vanishes bad value :=
  r3485_ok.vanishes big_ready (by decide +kernel)

theorem r3502_vanishes : (big.r3502.full K N big).Vanishes bad value :=
  r3502_ok.vanishes big_add_ready (by decide +kernel)

theorem r3591_vanishes : (big.r3591.full K N big).Vanishes bad value :=
  r3591_ok.vanishes big_add_ready (by decide +kernel)

theorem r2600_vanishes : (wide.r2600.full K N wide).Vanishes bad value :=
  r2600_ok.vanishes wide_add_ready (by decide +kernel)

theorem x249_vanishes : (wide.x249.full K N wide).Vanishes bad value :=
  x249_ok.vanishes wide_add_ready (by decide +kernel)

theorem r898_vanishes : (add.r898.full K N add).Vanishes bad value :=
  r898_ok.vanishes add_add_ready (by decide +kernel)

theorem r1625_vanishes : (add.r1625.full K N add).Vanishes bad value :=
  r1625_ok.vanishes add_add_ready (by decide +kernel)

theorem r3269_vanishes : (add.r3269.full K N add).Vanishes bad value :=
  r3269_ok.vanishes add_add_ready (by decide +kernel)

theorem r3331_vanishes : (add.r3331.full K N add).Vanishes bad value :=
  r3331_ok.vanishes add_add_ready (by decide +kernel)

theorem r3578_vanishes : (add.r3578.full K N add).Vanishes bad value :=
  r3578_ok.vanishes add_add_ready (by decide +kernel)

theorem x229_vanishes : (add.x229.full K N add).Vanishes bad value :=
  x229_ok.vanishes add_add_ready (by decide +kernel)

theorem x230_vanishes : (add.x230.full K N add).Vanishes bad value :=
  x230_ok.vanishes add_add_ready (by decide +kernel)

theorem x231_vanishes : (add.x231.full K N add).Vanishes bad value :=
  x231_ok.vanishes add_add_ready (by decide +kernel)

theorem x238_vanishes : (add.x238.full K N add).Vanishes bad value :=
  x238_ok.vanishes add_add_ready (by decide +kernel)

theorem x244_vanishes : (add.x244.full K N add).Vanishes bad value :=
  x244_ok.vanishes add_add_ready (by decide +kernel)

end QED.FourLoop.LoopB.NumB.System
