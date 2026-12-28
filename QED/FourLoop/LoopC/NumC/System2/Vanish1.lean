/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System2.Ready
public import QED.FourLoop.LoopC.NumC.System2.Rows10
public import QED.FourLoop.LoopC.NumC.System2.Rows11
public import QED.FourLoop.LoopC.NumC.System2.Rows12
public import QED.FourLoop.LoopC.NumC.System2.Rows13
public import QED.FourLoop.LoopC.NumC.System2.Rows4
public import QED.FourLoop.LoopC.NumC.System2.Rows5
public import QED.FourLoop.LoopC.NumC.System2.Rows6
public import QED.FourLoop.LoopC.NumC.System2.Rows7
public import QED.FourLoop.LoopC.NumC.System2.Rows8
public import QED.FourLoop.LoopC.NumC.System2.Rows9

/-!
# The relations of the certificates at `d = 4`, part 1

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopC.NumC.System2

variable {bad : Finset ℝ}

theorem r3907_vanishes :
    (tab.r3907.full K N tab).Vanishes bad value :=
  r3907_ok.vanishes tab_ready (by decide +kernel)

theorem r3911_vanishes :
    (tab.r3911.full K N tab).Vanishes bad value :=
  r3911_ok.vanishes tab_ready (by decide +kernel)

theorem r3915_vanishes :
    (tab.r3915.full K N tab).Vanishes bad value :=
  r3915_ok.vanishes tab_ready (by decide +kernel)

theorem r3917_vanishes :
    (tab.r3917.full K N tab).Vanishes bad value :=
  r3917_ok.vanishes tab_ready (by decide +kernel)

theorem r3919_vanishes :
    (tab.r3919.full K N tab).Vanishes bad value :=
  r3919_ok.vanishes tab_ready (by decide +kernel)

theorem r3921_vanishes :
    (tab.r3921.full K N tab).Vanishes bad value :=
  r3921_ok.vanishes tab_ready (by decide +kernel)

theorem r3923_vanishes :
    (tab.r3923.full K N tab).Vanishes bad value :=
  r3923_ok.vanishes tab_ready (by decide +kernel)

theorem r3929_vanishes :
    (tab.r3929.full K N tab).Vanishes bad value :=
  r3929_ok.vanishes tab_ready (by decide +kernel)

theorem r3930_vanishes :
    (tab.r3930.full K N tab).Vanishes bad value :=
  r3930_ok.vanishes tab_ready (by decide +kernel)

theorem r3936_vanishes :
    (tab.r3936.full K N tab).Vanishes bad value :=
  r3936_ok.vanishes tab_ready (by decide +kernel)

theorem r3938_vanishes :
    (tab.r3938.full K N tab).Vanishes bad value :=
  r3938_ok.vanishes tab_ready (by decide +kernel)

theorem r3939_vanishes :
    (tab.r3939.full K N tab).Vanishes bad value :=
  r3939_ok.vanishes tab_ready (by decide +kernel)

theorem r3990_vanishes :
    (tab.r3990.full K N tab).Vanishes bad value :=
  r3990_ok.vanishes tab_ready (by decide +kernel)

theorem r3992_vanishes :
    (tab.r3992.full K N tab).Vanishes bad value :=
  r3992_ok.vanishes tab_ready (by decide +kernel)

theorem r4106_vanishes :
    (tab.r4106.full K N tab).Vanishes bad value :=
  r4106_ok.vanishes tab_ready (by decide +kernel)

theorem r4119_vanishes :
    (tab.r4119.full K N tab).Vanishes bad value :=
  r4119_ok.vanishes tab_ready (by decide +kernel)

theorem r4140_vanishes :
    (tab.r4140.full K N tab).Vanishes bad value :=
  r4140_ok.vanishes tab_ready (by decide +kernel)

theorem r4149_vanishes :
    (tab.r4149.full K N tab).Vanishes bad value :=
  r4149_ok.vanishes tab_ready (by decide +kernel)

theorem r4172_vanishes :
    (tab.r4172.full K N tab).Vanishes bad value :=
  r4172_ok.vanishes tab_ready (by decide +kernel)

theorem r4217_vanishes :
    (tab.r4217.full K N tab).Vanishes bad value :=
  r4217_ok.vanishes tab_ready (by decide +kernel)

theorem r4218_vanishes :
    (tab.r4218.full K N tab).Vanishes bad value :=
  r4218_ok.vanishes tab_ready (by decide +kernel)

theorem r4238_vanishes :
    (tab.r4238.full K N tab).Vanishes bad value :=
  r4238_ok.vanishes tab_ready (by decide +kernel)

theorem x326_vanishes :
    (tab.x326.full K N tab).Vanishes bad value :=
  x326_ok.vanishes tab_ready (by decide +kernel)

theorem x327_vanishes :
    (tab.x327.full K N tab).Vanishes bad value :=
  x327_ok.vanishes tab_ready (by decide +kernel)

theorem x328_vanishes :
    (tab.x328.full K N tab).Vanishes bad value :=
  x328_ok.vanishes tab_ready (by decide +kernel)

theorem x329_vanishes :
    (tab.x329.full K N tab).Vanishes bad value :=
  x329_ok.vanishes tab_ready (by decide +kernel)

theorem x330_vanishes :
    (tab.x330.full K N tab).Vanishes bad value :=
  x330_ok.vanishes tab_ready (by decide +kernel)

theorem x331_vanishes :
    (tab.x331.full K N tab).Vanishes bad value :=
  x331_ok.vanishes tab_ready (by decide +kernel)

theorem x332_vanishes :
    (tab.x332.full K N tab).Vanishes bad value :=
  x332_ok.vanishes tab_ready (by decide +kernel)

theorem x333_vanishes :
    (tab.x333.full K N tab).Vanishes bad value :=
  x333_ok.vanishes tab_ready (by decide +kernel)

theorem x335_vanishes :
    (tab.x335.full K N tab).Vanishes bad value :=
  x335_ok.vanishes tab_ready (by decide +kernel)

theorem x336_vanishes :
    (tab.x336.full K N tab).Vanishes bad value :=
  x336_ok.vanishes tab_ready (by decide +kernel)

theorem x338_vanishes :
    (tab.x338.full K N tab).Vanishes bad value :=
  x338_ok.vanishes tab_ready (by decide +kernel)

theorem x339_vanishes :
    (tab.x339.full K N tab).Vanishes bad value :=
  x339_ok.vanishes tab_ready (by decide +kernel)

theorem x340_vanishes :
    (tab.x340.full K N tab).Vanishes bad value :=
  x340_ok.vanishes tab_ready (by decide +kernel)

theorem x341_vanishes :
    (tab.x341.full K N tab).Vanishes bad value :=
  x341_ok.vanishes tab_ready (by decide +kernel)

theorem x342_vanishes :
    (tab.x342.full K N tab).Vanishes bad value :=
  x342_ok.vanishes tab_ready (by decide +kernel)

theorem x343_vanishes :
    (tab.x343.full K N tab).Vanishes bad value :=
  x343_ok.vanishes tab_ready (by decide +kernel)

theorem x344_vanishes :
    (tab.x344.full K N tab).Vanishes bad value :=
  x344_ok.vanishes tab_ready (by decide +kernel)

theorem x345_vanishes :
    (tab.x345.full K N tab).Vanishes bad value :=
  x345_ok.vanishes tab_ready (by decide +kernel)

theorem x346_vanishes :
    (tab.x346.full K N tab).Vanishes bad value :=
  x346_ok.vanishes tab_ready (by decide +kernel)

theorem x347_vanishes :
    (tab.x347.full K N tab).Vanishes bad value :=
  x347_ok.vanishes tab_ready (by decide +kernel)

theorem x348_vanishes :
    (tab.x348.full K N tab).Vanishes bad value :=
  x348_ok.vanishes tab_ready (by decide +kernel)

theorem x349_vanishes :
    (tab.x349.full K N tab).Vanishes bad value :=
  x349_ok.vanishes tab_ready (by decide +kernel)

theorem x350_vanishes :
    (tab.x350.full K N tab).Vanishes bad value :=
  x350_ok.vanishes tab_ready (by decide +kernel)

theorem x351_vanishes :
    (tab.x351.full K N tab).Vanishes bad value :=
  x351_ok.vanishes tab_ready (by decide +kernel)

theorem x352_vanishes :
    (tab.x352.full K N tab).Vanishes bad value :=
  x352_ok.vanishes tab_ready (by decide +kernel)

theorem x354_vanishes :
    (tab.x354.full K N tab).Vanishes bad value :=
  x354_ok.vanishes tab_ready (by decide +kernel)

theorem x355_vanishes :
    (tab.x355.full K N tab).Vanishes bad value :=
  x355_ok.vanishes tab_ready (by decide +kernel)

theorem x358_vanishes :
    (tab.x358.full K N tab).Vanishes bad value :=
  x358_ok.vanishes tab_ready (by decide +kernel)

theorem x359_vanishes :
    (tab.x359.full K N tab).Vanishes bad value :=
  x359_ok.vanishes tab_ready (by decide +kernel)

theorem x360_vanishes :
    (tab.x360.full K N tab).Vanishes bad value :=
  x360_ok.vanishes tab_ready (by decide +kernel)

theorem x362_vanishes :
    (tab.x362.full K N tab).Vanishes bad value :=
  x362_ok.vanishes tab_ready (by decide +kernel)

theorem x363_vanishes :
    (tab.x363.full K N tab).Vanishes bad value :=
  x363_ok.vanishes tab_ready (by decide +kernel)

theorem x364_vanishes :
    (tab.x364.full K N tab).Vanishes bad value :=
  x364_ok.vanishes tab_ready (by decide +kernel)

theorem x365_vanishes :
    (tab.x365.full K N tab).Vanishes bad value :=
  x365_ok.vanishes tab_ready (by decide +kernel)

theorem x366_vanishes :
    (tab.x366.full K N tab).Vanishes bad value :=
  x366_ok.vanishes tab_ready (by decide +kernel)

theorem x367_vanishes :
    (tab.x367.full K N tab).Vanishes bad value :=
  x367_ok.vanishes tab_ready (by decide +kernel)

theorem x368_vanishes :
    (tab.x368.full K N tab).Vanishes bad value :=
  x368_ok.vanishes tab_ready (by decide +kernel)

theorem x369_vanishes :
    (tab.x369.full K N tab).Vanishes bad value :=
  x369_ok.vanishes tab_ready (by decide +kernel)

theorem x370_vanishes :
    (tab.x370.full K N tab).Vanishes bad value :=
  x370_ok.vanishes tab_ready (by decide +kernel)

theorem x371_vanishes :
    (tab.x371.full K N tab).Vanishes bad value :=
  x371_ok.vanishes tab_ready (by decide +kernel)

theorem x372_vanishes :
    (tab.x372.full K N tab).Vanishes bad value :=
  x372_ok.vanishes tab_ready (by decide +kernel)

theorem x373_vanishes :
    (tab.x373.full K N tab).Vanishes bad value :=
  x373_ok.vanishes tab_ready (by decide +kernel)

theorem x374_vanishes :
    (tab.x374.full K N tab).Vanishes bad value :=
  x374_ok.vanishes tab_ready (by decide +kernel)

theorem x375_vanishes :
    (tab.x375.full K N tab).Vanishes bad value :=
  x375_ok.vanishes tab_ready (by decide +kernel)

theorem x376_vanishes :
    (tab.x376.full K N tab).Vanishes bad value :=
  x376_ok.vanishes tab_ready (by decide +kernel)

theorem x377_vanishes :
    (tab.x377.full K N tab).Vanishes bad value :=
  x377_ok.vanishes tab_ready (by decide +kernel)

theorem x378_vanishes :
    (tab.x378.full K N tab).Vanishes bad value :=
  x378_ok.vanishes tab_ready (by decide +kernel)

theorem x379_vanishes :
    (tab.x379.full K N tab).Vanishes bad value :=
  x379_ok.vanishes tab_ready (by decide +kernel)

theorem x380_vanishes :
    (tab.x380.full K N tab).Vanishes bad value :=
  x380_ok.vanishes tab_ready (by decide +kernel)

theorem x381_vanishes :
    (tab.x381.full K N tab).Vanishes bad value :=
  x381_ok.vanishes tab_ready (by decide +kernel)

theorem x382_vanishes :
    (tab.x382.full K N tab).Vanishes bad value :=
  x382_ok.vanishes tab_ready (by decide +kernel)

theorem x383_vanishes :
    (tab.x383.full K N tab).Vanishes bad value :=
  x383_ok.vanishes tab_ready (by decide +kernel)

theorem x384_vanishes :
    (tab.x384.full K N tab).Vanishes bad value :=
  x384_ok.vanishes tab_ready (by decide +kernel)

theorem x385_vanishes :
    (tab.x385.full K N tab).Vanishes bad value :=
  x385_ok.vanishes tab_ready (by decide +kernel)

theorem x386_vanishes :
    (tab.x386.full K N tab).Vanishes bad value :=
  x386_ok.vanishes tab_ready (by decide +kernel)

theorem x387_vanishes :
    (tab.x387.full K N tab).Vanishes bad value :=
  x387_ok.vanishes tab_ready (by decide +kernel)

theorem x388_vanishes :
    (tab.x388.full K N tab).Vanishes bad value :=
  x388_ok.vanishes tab_ready (by decide +kernel)

theorem x389_vanishes :
    (tab.x389.full K N tab).Vanishes bad value :=
  x389_ok.vanishes tab_ready (by decide +kernel)

theorem x390_vanishes :
    (tab.x390.full K N tab).Vanishes bad value :=
  x390_ok.vanishes tab_ready (by decide +kernel)

theorem x391_vanishes :
    (tab.x391.full K N tab).Vanishes bad value :=
  x391_ok.vanishes tab_ready (by decide +kernel)

theorem x392_vanishes :
    (tab.x392.full K N tab).Vanishes bad value :=
  x392_ok.vanishes tab_ready (by decide +kernel)

theorem x393_vanishes :
    (tab.x393.full K N tab).Vanishes bad value :=
  x393_ok.vanishes tab_ready (by decide +kernel)

theorem x394_vanishes :
    (tab.x394.full K N tab).Vanishes bad value :=
  x394_ok.vanishes tab_ready (by decide +kernel)

theorem x395_vanishes :
    (tab.x395.full K N tab).Vanishes bad value :=
  x395_ok.vanishes tab_ready (by decide +kernel)

theorem x396_vanishes :
    (tab.x396.full K N tab).Vanishes bad value :=
  x396_ok.vanishes tab_ready (by decide +kernel)

theorem x397_vanishes :
    (tab.x397.full K N tab).Vanishes bad value :=
  x397_ok.vanishes tab_ready (by decide +kernel)

theorem x398_vanishes :
    (tab.x398.full K N tab).Vanishes bad value :=
  x398_ok.vanishes tab_ready (by decide +kernel)

theorem x399_vanishes :
    (tab.x399.full K N tab).Vanishes bad value :=
  x399_ok.vanishes tab_ready (by decide +kernel)

theorem x400_vanishes :
    (tab.x400.full K N tab).Vanishes bad value :=
  x400_ok.vanishes tab_ready (by decide +kernel)

theorem x401_vanishes :
    (tab.x401.full K N tab).Vanishes bad value :=
  x401_ok.vanishes tab_ready (by decide +kernel)

theorem x402_vanishes :
    (tab.x402.full K N tab).Vanishes bad value :=
  x402_ok.vanishes tab_ready (by decide +kernel)

theorem x403_vanishes :
    (tab.x403.full K N tab).Vanishes bad value :=
  x403_ok.vanishes tab_ready (by decide +kernel)

theorem x404_vanishes :
    (tab.x404.full K N tab).Vanishes bad value :=
  x404_ok.vanishes tab_ready (by decide +kernel)

theorem x405_vanishes :
    (tab.x405.full K N tab).Vanishes bad value :=
  x405_ok.vanishes tab_ready (by decide +kernel)

theorem x406_vanishes :
    (tab.x406.full K N tab).Vanishes bad value :=
  x406_ok.vanishes tab_ready (by decide +kernel)

theorem x407_vanishes :
    (tab.x407.full K N tab).Vanishes bad value :=
  x407_ok.vanishes tab_ready (by decide +kernel)

theorem x408_vanishes :
    (tab.x408.full K N tab).Vanishes bad value :=
  x408_ok.vanishes tab_ready (by decide +kernel)

theorem x409_vanishes :
    (tab.x409.full K N tab).Vanishes bad value :=
  x409_ok.vanishes tab_ready (by decide +kernel)

theorem x410_vanishes :
    (tab.x410.full K N tab).Vanishes bad value :=
  x410_ok.vanishes tab_ready (by decide +kernel)

theorem x411_vanishes :
    (tab.x411.full K N tab).Vanishes bad value :=
  x411_ok.vanishes tab_ready (by decide +kernel)

theorem x412_vanishes :
    (tab.x412.full K N tab).Vanishes bad value :=
  x412_ok.vanishes tab_ready (by decide +kernel)

theorem x413_vanishes :
    (tab.x413.full K N tab).Vanishes bad value :=
  x413_ok.vanishes tab_ready (by decide +kernel)

theorem x414_vanishes :
    (tab.x414.full K N tab).Vanishes bad value :=
  x414_ok.vanishes tab_ready (by decide +kernel)

theorem x415_vanishes :
    (tab.x415.full K N tab).Vanishes bad value :=
  x415_ok.vanishes tab_ready (by decide +kernel)

theorem x416_vanishes :
    (tab.x416.full K N tab).Vanishes bad value :=
  x416_ok.vanishes tab_ready (by decide +kernel)

theorem x417_vanishes :
    (tab.x417.full K N tab).Vanishes bad value :=
  x417_ok.vanishes tab_ready (by decide +kernel)

theorem x418_vanishes :
    (tab.x418.full K N tab).Vanishes bad value :=
  x418_ok.vanishes tab_ready (by decide +kernel)

theorem x419_vanishes :
    (tab.x419.full K N tab).Vanishes bad value :=
  x419_ok.vanishes tab_ready (by decide +kernel)

theorem x420_vanishes :
    (tab.x420.full K N tab).Vanishes bad value :=
  x420_ok.vanishes tab_ready (by decide +kernel)

theorem x421_vanishes :
    (tab.x421.full K N tab).Vanishes bad value :=
  x421_ok.vanishes tab_ready (by decide +kernel)

theorem x422_vanishes :
    (tab.x422.full K N tab).Vanishes bad value :=
  x422_ok.vanishes tab_ready (by decide +kernel)

theorem x423_vanishes :
    (tab.x423.full K N tab).Vanishes bad value :=
  x423_ok.vanishes tab_ready (by decide +kernel)

theorem x424_vanishes :
    (tab.x424.full K N tab).Vanishes bad value :=
  x424_ok.vanishes tab_ready (by decide +kernel)

theorem x425_vanishes :
    (tab.x425.full K N tab).Vanishes bad value :=
  x425_ok.vanishes tab_ready (by decide +kernel)

theorem x426_vanishes :
    (tab.x426.full K N tab).Vanishes bad value :=
  x426_ok.vanishes tab_ready (by decide +kernel)

theorem x427_vanishes :
    (tab.x427.full K N tab).Vanishes bad value :=
  x427_ok.vanishes tab_ready (by decide +kernel)

theorem x428_vanishes :
    (tab.x428.full K N tab).Vanishes bad value :=
  x428_ok.vanishes tab_ready (by decide +kernel)

theorem x429_vanishes :
    (tab.x429.full K N tab).Vanishes bad value :=
  x429_ok.vanishes tab_ready (by decide +kernel)

theorem x430_vanishes :
    (tab.x430.full K N tab).Vanishes bad value :=
  x430_ok.vanishes tab_ready (by decide +kernel)

theorem x431_vanishes :
    (tab.x431.full K N tab).Vanishes bad value :=
  x431_ok.vanishes tab_ready (by decide +kernel)

theorem x432_vanishes :
    (tab.x432.full K N tab).Vanishes bad value :=
  x432_ok.vanishes tab_ready (by decide +kernel)

theorem x433_vanishes :
    (tab.x433.full K N tab).Vanishes bad value :=
  x433_ok.vanishes tab_ready (by decide +kernel)

theorem x434_vanishes :
    (tab.x434.full K N tab).Vanishes bad value :=
  x434_ok.vanishes tab_ready (by decide +kernel)

theorem x435_vanishes :
    (tab.x435.full K N tab).Vanishes bad value :=
  x435_ok.vanishes tab_ready (by decide +kernel)

theorem x436_vanishes :
    (tab.x436.full K N tab).Vanishes bad value :=
  x436_ok.vanishes tab_ready (by decide +kernel)

theorem x437_vanishes :
    (tab.x437.full K N tab).Vanishes bad value :=
  x437_ok.vanishes tab_ready (by decide +kernel)

theorem x438_vanishes :
    (tab.x438.full K N tab).Vanishes bad value :=
  x438_ok.vanishes tab_ready (by decide +kernel)

theorem x439_vanishes :
    (tab.x439.full K N tab).Vanishes bad value :=
  x439_ok.vanishes tab_ready (by decide +kernel)

theorem x440_vanishes :
    (tab.x440.full K N tab).Vanishes bad value :=
  x440_ok.vanishes tab_ready (by decide +kernel)

theorem x441_vanishes :
    (tab.x441.full K N tab).Vanishes bad value :=
  x441_ok.vanishes tab_ready (by decide +kernel)

theorem x442_vanishes :
    (tab.x442.full K N tab).Vanishes bad value :=
  x442_ok.vanishes tab_ready (by decide +kernel)

theorem x443_vanishes :
    (tab.x443.full K N tab).Vanishes bad value :=
  x443_ok.vanishes tab_ready (by decide +kernel)

theorem x444_vanishes :
    (tab.x444.full K N tab).Vanishes bad value :=
  x444_ok.vanishes tab_ready (by decide +kernel)

theorem x445_vanishes :
    (tab.x445.full K N tab).Vanishes bad value :=
  x445_ok.vanishes tab_ready (by decide +kernel)

theorem x446_vanishes :
    (tab.x446.full K N tab).Vanishes bad value :=
  x446_ok.vanishes tab_ready (by decide +kernel)

theorem x447_vanishes :
    (tab.x447.full K N tab).Vanishes bad value :=
  x447_ok.vanishes tab_ready (by decide +kernel)

theorem x448_vanishes :
    (tab.x448.full K N tab).Vanishes bad value :=
  x448_ok.vanishes tab_ready (by decide +kernel)

theorem x449_vanishes :
    (tab.x449.full K N tab).Vanishes bad value :=
  x449_ok.vanishes tab_ready (by decide +kernel)

theorem r1492_vanishes :
    (big.r1492.full K N big).Vanishes bad value :=
  r1492_ok.vanishes big_ready (by decide +kernel)

theorem r2654_vanishes :
    (big.r2654.full K N big).Vanishes bad value :=
  r2654_ok.vanishes big_ready (by decide +kernel)

theorem x334_vanishes :
    (big.x334.full K N big).Vanishes bad value :=
  x334_ok.vanishes big_ready (by decide +kernel)

theorem x337_vanishes :
    (big.x337.full K N big).Vanishes bad value :=
  x337_ok.vanishes big_ready (by decide +kernel)

theorem x353_vanishes :
    (big.x353.full K N big).Vanishes bad value :=
  x353_ok.vanishes big_ready (by decide +kernel)

theorem x356_vanishes :
    (big.x356.full K N big).Vanishes bad value :=
  x356_ok.vanishes big_ready (by decide +kernel)

theorem x357_vanishes :
    (big.x357.full K N big).Vanishes bad value :=
  x357_ok.vanishes big_ready (by decide +kernel)

theorem x361_vanishes :
    (big.x361.full K N big).Vanishes bad value :=
  x361_ok.vanishes big_ready (by decide +kernel)

end QED.FourLoop.LoopC.NumC.System2
