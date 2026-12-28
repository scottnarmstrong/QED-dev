/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System.Ready
public import QED.FourLoop.LoopC.NumC.System.Rows2
public import QED.FourLoop.LoopC.NumC.System.Rows3
public import QED.FourLoop.LoopC.NumC.System.Rows4

/-!
# The relations of the certificates at `d = 4`, part 1

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopC.NumC.System

variable {bad : Finset ℝ}

theorem r272_vanishes :
    (tab.r272.full K N tab).Vanishes bad value :=
  r272_ok.vanishes tab_ready (by decide +kernel)

theorem r274_vanishes :
    (tab.r274.full K N tab).Vanishes bad value :=
  r274_ok.vanishes tab_ready (by decide +kernel)

theorem r275_vanishes :
    (tab.r275.full K N tab).Vanishes bad value :=
  r275_ok.vanishes tab_ready (by decide +kernel)

theorem r276_vanishes :
    (tab.r276.full K N tab).Vanishes bad value :=
  r276_ok.vanishes tab_ready (by decide +kernel)

theorem r277_vanishes :
    (tab.r277.full K N tab).Vanishes bad value :=
  r277_ok.vanishes tab_ready (by decide +kernel)

theorem r294_vanishes :
    (tab.r294.full K N tab).Vanishes bad value :=
  r294_ok.vanishes tab_ready (by decide +kernel)

theorem r303_vanishes :
    (tab.r303.full K N tab).Vanishes bad value :=
  r303_ok.vanishes tab_ready (by decide +kernel)

theorem r307_vanishes :
    (tab.r307.full K N tab).Vanishes bad value :=
  r307_ok.vanishes tab_ready (by decide +kernel)

theorem r308_vanishes :
    (tab.r308.full K N tab).Vanishes bad value :=
  r308_ok.vanishes tab_ready (by decide +kernel)

theorem r309_vanishes :
    (tab.r309.full K N tab).Vanishes bad value :=
  r309_ok.vanishes tab_ready (by decide +kernel)

theorem r311_vanishes :
    (tab.r311.full K N tab).Vanishes bad value :=
  r311_ok.vanishes tab_ready (by decide +kernel)

theorem r312_vanishes :
    (tab.r312.full K N tab).Vanishes bad value :=
  r312_ok.vanishes tab_ready (by decide +kernel)

theorem r313_vanishes :
    (tab.r313.full K N tab).Vanishes bad value :=
  r313_ok.vanishes tab_ready (by decide +kernel)

theorem r315_vanishes :
    (tab.r315.full K N tab).Vanishes bad value :=
  r315_ok.vanishes tab_ready (by decide +kernel)

theorem r320_vanishes :
    (tab.r320.full K N tab).Vanishes bad value :=
  r320_ok.vanishes tab_ready (by decide +kernel)

theorem r321_vanishes :
    (tab.r321.full K N tab).Vanishes bad value :=
  r321_ok.vanishes tab_ready (by decide +kernel)

theorem r322_vanishes :
    (tab.r322.full K N tab).Vanishes bad value :=
  r322_ok.vanishes tab_ready (by decide +kernel)

theorem r323_vanishes :
    (tab.r323.full K N tab).Vanishes bad value :=
  r323_ok.vanishes tab_ready (by decide +kernel)

theorem r324_vanishes :
    (tab.r324.full K N tab).Vanishes bad value :=
  r324_ok.vanishes tab_ready (by decide +kernel)

theorem r325_vanishes :
    (tab.r325.full K N tab).Vanishes bad value :=
  r325_ok.vanishes tab_ready (by decide +kernel)

theorem r326_vanishes :
    (tab.r326.full K N tab).Vanishes bad value :=
  r326_ok.vanishes tab_ready (by decide +kernel)

theorem r327_vanishes :
    (tab.r327.full K N tab).Vanishes bad value :=
  r327_ok.vanishes tab_ready (by decide +kernel)

theorem r331_vanishes :
    (tab.r331.full K N tab).Vanishes bad value :=
  r331_ok.vanishes tab_ready (by decide +kernel)

theorem r333_vanishes :
    (tab.r333.full K N tab).Vanishes bad value :=
  r333_ok.vanishes tab_ready (by decide +kernel)

theorem r334_vanishes :
    (tab.r334.full K N tab).Vanishes bad value :=
  r334_ok.vanishes tab_ready (by decide +kernel)

theorem r335_vanishes :
    (tab.r335.full K N tab).Vanishes bad value :=
  r335_ok.vanishes tab_ready (by decide +kernel)

theorem r336_vanishes :
    (tab.r336.full K N tab).Vanishes bad value :=
  r336_ok.vanishes tab_ready (by decide +kernel)

theorem r337_vanishes :
    (tab.r337.full K N tab).Vanishes bad value :=
  r337_ok.vanishes tab_ready (by decide +kernel)

theorem r339_vanishes :
    (tab.r339.full K N tab).Vanishes bad value :=
  r339_ok.vanishes tab_ready (by decide +kernel)

theorem r340_vanishes :
    (tab.r340.full K N tab).Vanishes bad value :=
  r340_ok.vanishes tab_ready (by decide +kernel)

theorem r341_vanishes :
    (tab.r341.full K N tab).Vanishes bad value :=
  r341_ok.vanishes tab_ready (by decide +kernel)

theorem r343_vanishes :
    (tab.r343.full K N tab).Vanishes bad value :=
  r343_ok.vanishes tab_ready (by decide +kernel)

theorem r344_vanishes :
    (tab.r344.full K N tab).Vanishes bad value :=
  r344_ok.vanishes tab_ready (by decide +kernel)

theorem r345_vanishes :
    (tab.r345.full K N tab).Vanishes bad value :=
  r345_ok.vanishes tab_ready (by decide +kernel)

theorem r347_vanishes :
    (tab.r347.full K N tab).Vanishes bad value :=
  r347_ok.vanishes tab_ready (by decide +kernel)

theorem r349_vanishes :
    (tab.r349.full K N tab).Vanishes bad value :=
  r349_ok.vanishes tab_ready (by decide +kernel)

theorem r352_vanishes :
    (tab.r352.full K N tab).Vanishes bad value :=
  r352_ok.vanishes tab_ready (by decide +kernel)

theorem r353_vanishes :
    (tab.r353.full K N tab).Vanishes bad value :=
  r353_ok.vanishes tab_ready (by decide +kernel)

theorem r354_vanishes :
    (tab.r354.full K N tab).Vanishes bad value :=
  r354_ok.vanishes tab_ready (by decide +kernel)

theorem r360_vanishes :
    (tab.r360.full K N tab).Vanishes bad value :=
  r360_ok.vanishes tab_ready (by decide +kernel)

theorem r362_vanishes :
    (tab.r362.full K N tab).Vanishes bad value :=
  r362_ok.vanishes tab_ready (by decide +kernel)

theorem r363_vanishes :
    (tab.r363.full K N tab).Vanishes bad value :=
  r363_ok.vanishes tab_ready (by decide +kernel)

theorem r366_vanishes :
    (tab.r366.full K N tab).Vanishes bad value :=
  r366_ok.vanishes tab_ready (by decide +kernel)

theorem r367_vanishes :
    (tab.r367.full K N tab).Vanishes bad value :=
  r367_ok.vanishes tab_ready (by decide +kernel)

theorem r369_vanishes :
    (tab.r369.full K N tab).Vanishes bad value :=
  r369_ok.vanishes tab_ready (by decide +kernel)

theorem r370_vanishes :
    (tab.r370.full K N tab).Vanishes bad value :=
  r370_ok.vanishes tab_ready (by decide +kernel)

theorem r372_vanishes :
    (tab.r372.full K N tab).Vanishes bad value :=
  r372_ok.vanishes tab_ready (by decide +kernel)

theorem r374_vanishes :
    (tab.r374.full K N tab).Vanishes bad value :=
  r374_ok.vanishes tab_ready (by decide +kernel)

theorem r377_vanishes :
    (tab.r377.full K N tab).Vanishes bad value :=
  r377_ok.vanishes tab_ready (by decide +kernel)

theorem r380_vanishes :
    (tab.r380.full K N tab).Vanishes bad value :=
  r380_ok.vanishes tab_ready (by decide +kernel)

theorem r381_vanishes :
    (tab.r381.full K N tab).Vanishes bad value :=
  r381_ok.vanishes tab_ready (by decide +kernel)

theorem r382_vanishes :
    (tab.r382.full K N tab).Vanishes bad value :=
  r382_ok.vanishes tab_ready (by decide +kernel)

theorem r383_vanishes :
    (tab.r383.full K N tab).Vanishes bad value :=
  r383_ok.vanishes tab_ready (by decide +kernel)

theorem r384_vanishes :
    (tab.r384.full K N tab).Vanishes bad value :=
  r384_ok.vanishes tab_ready (by decide +kernel)

theorem r385_vanishes :
    (tab.r385.full K N tab).Vanishes bad value :=
  r385_ok.vanishes tab_ready (by decide +kernel)

theorem r388_vanishes :
    (tab.r388.full K N tab).Vanishes bad value :=
  r388_ok.vanishes tab_ready (by decide +kernel)

theorem r392_vanishes :
    (tab.r392.full K N tab).Vanishes bad value :=
  r392_ok.vanishes tab_ready (by decide +kernel)

theorem r393_vanishes :
    (tab.r393.full K N tab).Vanishes bad value :=
  r393_ok.vanishes tab_ready (by decide +kernel)

theorem r394_vanishes :
    (tab.r394.full K N tab).Vanishes bad value :=
  r394_ok.vanishes tab_ready (by decide +kernel)

theorem r395_vanishes :
    (tab.r395.full K N tab).Vanishes bad value :=
  r395_ok.vanishes tab_ready (by decide +kernel)

theorem r396_vanishes :
    (tab.r396.full K N tab).Vanishes bad value :=
  r396_ok.vanishes tab_ready (by decide +kernel)

theorem r397_vanishes :
    (tab.r397.full K N tab).Vanishes bad value :=
  r397_ok.vanishes tab_ready (by decide +kernel)

theorem r399_vanishes :
    (tab.r399.full K N tab).Vanishes bad value :=
  r399_ok.vanishes tab_ready (by decide +kernel)

theorem r402_vanishes :
    (tab.r402.full K N tab).Vanishes bad value :=
  r402_ok.vanishes tab_ready (by decide +kernel)

theorem r403_vanishes :
    (tab.r403.full K N tab).Vanishes bad value :=
  r403_ok.vanishes tab_ready (by decide +kernel)

theorem r405_vanishes :
    (tab.r405.full K N tab).Vanishes bad value :=
  r405_ok.vanishes tab_ready (by decide +kernel)

theorem r406_vanishes :
    (tab.r406.full K N tab).Vanishes bad value :=
  r406_ok.vanishes tab_ready (by decide +kernel)

theorem r407_vanishes :
    (tab.r407.full K N tab).Vanishes bad value :=
  r407_ok.vanishes tab_ready (by decide +kernel)

theorem r409_vanishes :
    (tab.r409.full K N tab).Vanishes bad value :=
  r409_ok.vanishes tab_ready (by decide +kernel)

theorem r410_vanishes :
    (tab.r410.full K N tab).Vanishes bad value :=
  r410_ok.vanishes tab_ready (by decide +kernel)

theorem r411_vanishes :
    (tab.r411.full K N tab).Vanishes bad value :=
  r411_ok.vanishes tab_ready (by decide +kernel)

theorem r412_vanishes :
    (tab.r412.full K N tab).Vanishes bad value :=
  r412_ok.vanishes tab_ready (by decide +kernel)

theorem r414_vanishes :
    (tab.r414.full K N tab).Vanishes bad value :=
  r414_ok.vanishes tab_ready (by decide +kernel)

theorem r415_vanishes :
    (tab.r415.full K N tab).Vanishes bad value :=
  r415_ok.vanishes tab_ready (by decide +kernel)

theorem r416_vanishes :
    (tab.r416.full K N tab).Vanishes bad value :=
  r416_ok.vanishes tab_ready (by decide +kernel)

theorem r418_vanishes :
    (tab.r418.full K N tab).Vanishes bad value :=
  r418_ok.vanishes tab_ready (by decide +kernel)

theorem r419_vanishes :
    (tab.r419.full K N tab).Vanishes bad value :=
  r419_ok.vanishes tab_ready (by decide +kernel)

theorem r423_vanishes :
    (tab.r423.full K N tab).Vanishes bad value :=
  r423_ok.vanishes tab_ready (by decide +kernel)

theorem r424_vanishes :
    (tab.r424.full K N tab).Vanishes bad value :=
  r424_ok.vanishes tab_ready (by decide +kernel)

theorem r425_vanishes :
    (tab.r425.full K N tab).Vanishes bad value :=
  r425_ok.vanishes tab_ready (by decide +kernel)

theorem r430_vanishes :
    (tab.r430.full K N tab).Vanishes bad value :=
  r430_ok.vanishes tab_ready (by decide +kernel)

theorem r433_vanishes :
    (tab.r433.full K N tab).Vanishes bad value :=
  r433_ok.vanishes tab_ready (by decide +kernel)

theorem r435_vanishes :
    (tab.r435.full K N tab).Vanishes bad value :=
  r435_ok.vanishes tab_ready (by decide +kernel)

theorem r436_vanishes :
    (tab.r436.full K N tab).Vanishes bad value :=
  r436_ok.vanishes tab_ready (by decide +kernel)

theorem r441_vanishes :
    (tab.r441.full K N tab).Vanishes bad value :=
  r441_ok.vanishes tab_ready (by decide +kernel)

theorem r446_vanishes :
    (tab.r446.full K N tab).Vanishes bad value :=
  r446_ok.vanishes tab_ready (by decide +kernel)

theorem r448_vanishes :
    (tab.r448.full K N tab).Vanishes bad value :=
  r448_ok.vanishes tab_ready (by decide +kernel)

theorem r450_vanishes :
    (tab.r450.full K N tab).Vanishes bad value :=
  r450_ok.vanishes tab_ready (by decide +kernel)

theorem r451_vanishes :
    (tab.r451.full K N tab).Vanishes bad value :=
  r451_ok.vanishes tab_ready (by decide +kernel)

theorem r452_vanishes :
    (tab.r452.full K N tab).Vanishes bad value :=
  r452_ok.vanishes tab_ready (by decide +kernel)

theorem r459_vanishes :
    (tab.r459.full K N tab).Vanishes bad value :=
  r459_ok.vanishes tab_ready (by decide +kernel)

theorem r460_vanishes :
    (tab.r460.full K N tab).Vanishes bad value :=
  r460_ok.vanishes tab_ready (by decide +kernel)

theorem r461_vanishes :
    (tab.r461.full K N tab).Vanishes bad value :=
  r461_ok.vanishes tab_ready (by decide +kernel)

theorem r463_vanishes :
    (tab.r463.full K N tab).Vanishes bad value :=
  r463_ok.vanishes tab_ready (by decide +kernel)

theorem r465_vanishes :
    (tab.r465.full K N tab).Vanishes bad value :=
  r465_ok.vanishes tab_ready (by decide +kernel)

theorem r466_vanishes :
    (tab.r466.full K N tab).Vanishes bad value :=
  r466_ok.vanishes tab_ready (by decide +kernel)

theorem r467_vanishes :
    (tab.r467.full K N tab).Vanishes bad value :=
  r467_ok.vanishes tab_ready (by decide +kernel)

theorem r469_vanishes :
    (tab.r469.full K N tab).Vanishes bad value :=
  r469_ok.vanishes tab_ready (by decide +kernel)

theorem r470_vanishes :
    (tab.r470.full K N tab).Vanishes bad value :=
  r470_ok.vanishes tab_ready (by decide +kernel)

theorem r472_vanishes :
    (tab.r472.full K N tab).Vanishes bad value :=
  r472_ok.vanishes tab_ready (by decide +kernel)

theorem r473_vanishes :
    (tab.r473.full K N tab).Vanishes bad value :=
  r473_ok.vanishes tab_ready (by decide +kernel)

theorem r475_vanishes :
    (tab.r475.full K N tab).Vanishes bad value :=
  r475_ok.vanishes tab_ready (by decide +kernel)

theorem r476_vanishes :
    (tab.r476.full K N tab).Vanishes bad value :=
  r476_ok.vanishes tab_ready (by decide +kernel)

theorem r477_vanishes :
    (tab.r477.full K N tab).Vanishes bad value :=
  r477_ok.vanishes tab_ready (by decide +kernel)

theorem r478_vanishes :
    (tab.r478.full K N tab).Vanishes bad value :=
  r478_ok.vanishes tab_ready (by decide +kernel)

theorem r480_vanishes :
    (tab.r480.full K N tab).Vanishes bad value :=
  r480_ok.vanishes tab_ready (by decide +kernel)

theorem r481_vanishes :
    (tab.r481.full K N tab).Vanishes bad value :=
  r481_ok.vanishes tab_ready (by decide +kernel)

theorem r483_vanishes :
    (tab.r483.full K N tab).Vanishes bad value :=
  r483_ok.vanishes tab_ready (by decide +kernel)

theorem r484_vanishes :
    (tab.r484.full K N tab).Vanishes bad value :=
  r484_ok.vanishes tab_ready (by decide +kernel)

theorem r485_vanishes :
    (tab.r485.full K N tab).Vanishes bad value :=
  r485_ok.vanishes tab_ready (by decide +kernel)

theorem r487_vanishes :
    (tab.r487.full K N tab).Vanishes bad value :=
  r487_ok.vanishes tab_ready (by decide +kernel)

theorem r489_vanishes :
    (tab.r489.full K N tab).Vanishes bad value :=
  r489_ok.vanishes tab_ready (by decide +kernel)

theorem r490_vanishes :
    (tab.r490.full K N tab).Vanishes bad value :=
  r490_ok.vanishes tab_ready (by decide +kernel)

theorem r492_vanishes :
    (tab.r492.full K N tab).Vanishes bad value :=
  r492_ok.vanishes tab_ready (by decide +kernel)

theorem r493_vanishes :
    (tab.r493.full K N tab).Vanishes bad value :=
  r493_ok.vanishes tab_ready (by decide +kernel)

theorem r494_vanishes :
    (tab.r494.full K N tab).Vanishes bad value :=
  r494_ok.vanishes tab_ready (by decide +kernel)

theorem r495_vanishes :
    (tab.r495.full K N tab).Vanishes bad value :=
  r495_ok.vanishes tab_ready (by decide +kernel)

theorem r497_vanishes :
    (tab.r497.full K N tab).Vanishes bad value :=
  r497_ok.vanishes tab_ready (by decide +kernel)

theorem r499_vanishes :
    (tab.r499.full K N tab).Vanishes bad value :=
  r499_ok.vanishes tab_ready (by decide +kernel)

theorem r505_vanishes :
    (tab.r505.full K N tab).Vanishes bad value :=
  r505_ok.vanishes tab_ready (by decide +kernel)

theorem r507_vanishes :
    (tab.r507.full K N tab).Vanishes bad value :=
  r507_ok.vanishes tab_ready (by decide +kernel)

theorem r508_vanishes :
    (tab.r508.full K N tab).Vanishes bad value :=
  r508_ok.vanishes tab_ready (by decide +kernel)

theorem r510_vanishes :
    (tab.r510.full K N tab).Vanishes bad value :=
  r510_ok.vanishes tab_ready (by decide +kernel)

theorem r511_vanishes :
    (tab.r511.full K N tab).Vanishes bad value :=
  r511_ok.vanishes tab_ready (by decide +kernel)

theorem r512_vanishes :
    (tab.r512.full K N tab).Vanishes bad value :=
  r512_ok.vanishes tab_ready (by decide +kernel)

theorem r513_vanishes :
    (tab.r513.full K N tab).Vanishes bad value :=
  r513_ok.vanishes tab_ready (by decide +kernel)

theorem r514_vanishes :
    (tab.r514.full K N tab).Vanishes bad value :=
  r514_ok.vanishes tab_ready (by decide +kernel)

theorem r516_vanishes :
    (tab.r516.full K N tab).Vanishes bad value :=
  r516_ok.vanishes tab_ready (by decide +kernel)

theorem r517_vanishes :
    (tab.r517.full K N tab).Vanishes bad value :=
  r517_ok.vanishes tab_ready (by decide +kernel)

theorem r518_vanishes :
    (tab.r518.full K N tab).Vanishes bad value :=
  r518_ok.vanishes tab_ready (by decide +kernel)

theorem r519_vanishes :
    (tab.r519.full K N tab).Vanishes bad value :=
  r519_ok.vanishes tab_ready (by decide +kernel)

theorem r520_vanishes :
    (tab.r520.full K N tab).Vanishes bad value :=
  r520_ok.vanishes tab_ready (by decide +kernel)

theorem r521_vanishes :
    (tab.r521.full K N tab).Vanishes bad value :=
  r521_ok.vanishes tab_ready (by decide +kernel)

theorem r522_vanishes :
    (tab.r522.full K N tab).Vanishes bad value :=
  r522_ok.vanishes tab_ready (by decide +kernel)

theorem r524_vanishes :
    (tab.r524.full K N tab).Vanishes bad value :=
  r524_ok.vanishes tab_ready (by decide +kernel)

theorem r525_vanishes :
    (tab.r525.full K N tab).Vanishes bad value :=
  r525_ok.vanishes tab_ready (by decide +kernel)

theorem r527_vanishes :
    (tab.r527.full K N tab).Vanishes bad value :=
  r527_ok.vanishes tab_ready (by decide +kernel)

theorem r531_vanishes :
    (tab.r531.full K N tab).Vanishes bad value :=
  r531_ok.vanishes tab_ready (by decide +kernel)

theorem r535_vanishes :
    (tab.r535.full K N tab).Vanishes bad value :=
  r535_ok.vanishes tab_ready (by decide +kernel)

theorem r537_vanishes :
    (tab.r537.full K N tab).Vanishes bad value :=
  r537_ok.vanishes tab_ready (by decide +kernel)

theorem r540_vanishes :
    (tab.r540.full K N tab).Vanishes bad value :=
  r540_ok.vanishes tab_ready (by decide +kernel)

theorem r541_vanishes :
    (tab.r541.full K N tab).Vanishes bad value :=
  r541_ok.vanishes tab_ready (by decide +kernel)

theorem r542_vanishes :
    (tab.r542.full K N tab).Vanishes bad value :=
  r542_ok.vanishes tab_ready (by decide +kernel)

theorem r543_vanishes :
    (tab.r543.full K N tab).Vanishes bad value :=
  r543_ok.vanishes tab_ready (by decide +kernel)

theorem r544_vanishes :
    (tab.r544.full K N tab).Vanishes bad value :=
  r544_ok.vanishes tab_ready (by decide +kernel)

theorem r545_vanishes :
    (tab.r545.full K N tab).Vanishes bad value :=
  r545_ok.vanishes tab_ready (by decide +kernel)

theorem r550_vanishes :
    (tab.r550.full K N tab).Vanishes bad value :=
  r550_ok.vanishes tab_ready (by decide +kernel)

theorem r551_vanishes :
    (tab.r551.full K N tab).Vanishes bad value :=
  r551_ok.vanishes tab_ready (by decide +kernel)

theorem r552_vanishes :
    (tab.r552.full K N tab).Vanishes bad value :=
  r552_ok.vanishes tab_ready (by decide +kernel)

theorem r553_vanishes :
    (tab.r553.full K N tab).Vanishes bad value :=
  r553_ok.vanishes tab_ready (by decide +kernel)

theorem r554_vanishes :
    (tab.r554.full K N tab).Vanishes bad value :=
  r554_ok.vanishes tab_ready (by decide +kernel)

theorem r559_vanishes :
    (tab.r559.full K N tab).Vanishes bad value :=
  r559_ok.vanishes tab_ready (by decide +kernel)

theorem r560_vanishes :
    (tab.r560.full K N tab).Vanishes bad value :=
  r560_ok.vanishes tab_ready (by decide +kernel)

theorem r562_vanishes :
    (tab.r562.full K N tab).Vanishes bad value :=
  r562_ok.vanishes tab_ready (by decide +kernel)

theorem r563_vanishes :
    (tab.r563.full K N tab).Vanishes bad value :=
  r563_ok.vanishes tab_ready (by decide +kernel)

theorem r564_vanishes :
    (tab.r564.full K N tab).Vanishes bad value :=
  r564_ok.vanishes tab_ready (by decide +kernel)

theorem r565_vanishes :
    (tab.r565.full K N tab).Vanishes bad value :=
  r565_ok.vanishes tab_ready (by decide +kernel)

theorem r566_vanishes :
    (tab.r566.full K N tab).Vanishes bad value :=
  r566_ok.vanishes tab_ready (by decide +kernel)

theorem r570_vanishes :
    (tab.r570.full K N tab).Vanishes bad value :=
  r570_ok.vanishes tab_ready (by decide +kernel)

theorem r571_vanishes :
    (tab.r571.full K N tab).Vanishes bad value :=
  r571_ok.vanishes tab_ready (by decide +kernel)

theorem r572_vanishes :
    (tab.r572.full K N tab).Vanishes bad value :=
  r572_ok.vanishes tab_ready (by decide +kernel)

theorem r573_vanishes :
    (tab.r573.full K N tab).Vanishes bad value :=
  r573_ok.vanishes tab_ready (by decide +kernel)

theorem r574_vanishes :
    (tab.r574.full K N tab).Vanishes bad value :=
  r574_ok.vanishes tab_ready (by decide +kernel)

theorem r575_vanishes :
    (tab.r575.full K N tab).Vanishes bad value :=
  r575_ok.vanishes tab_ready (by decide +kernel)

theorem r582_vanishes :
    (tab.r582.full K N tab).Vanishes bad value :=
  r582_ok.vanishes tab_ready (by decide +kernel)

theorem r583_vanishes :
    (tab.r583.full K N tab).Vanishes bad value :=
  r583_ok.vanishes tab_ready (by decide +kernel)

theorem r584_vanishes :
    (tab.r584.full K N tab).Vanishes bad value :=
  r584_ok.vanishes tab_ready (by decide +kernel)

theorem r585_vanishes :
    (tab.r585.full K N tab).Vanishes bad value :=
  r585_ok.vanishes tab_ready (by decide +kernel)

theorem r587_vanishes :
    (tab.r587.full K N tab).Vanishes bad value :=
  r587_ok.vanishes tab_ready (by decide +kernel)

theorem r588_vanishes :
    (tab.r588.full K N tab).Vanishes bad value :=
  r588_ok.vanishes tab_ready (by decide +kernel)

theorem r589_vanishes :
    (tab.r589.full K N tab).Vanishes bad value :=
  r589_ok.vanishes tab_ready (by decide +kernel)

theorem r590_vanishes :
    (tab.r590.full K N tab).Vanishes bad value :=
  r590_ok.vanishes tab_ready (by decide +kernel)

theorem r591_vanishes :
    (tab.r591.full K N tab).Vanishes bad value :=
  r591_ok.vanishes tab_ready (by decide +kernel)

theorem r592_vanishes :
    (tab.r592.full K N tab).Vanishes bad value :=
  r592_ok.vanishes tab_ready (by decide +kernel)

theorem r597_vanishes :
    (tab.r597.full K N tab).Vanishes bad value :=
  r597_ok.vanishes tab_ready (by decide +kernel)

theorem r603_vanishes :
    (tab.r603.full K N tab).Vanishes bad value :=
  r603_ok.vanishes tab_ready (by decide +kernel)

theorem r604_vanishes :
    (tab.r604.full K N tab).Vanishes bad value :=
  r604_ok.vanishes tab_ready (by decide +kernel)

theorem r606_vanishes :
    (tab.r606.full K N tab).Vanishes bad value :=
  r606_ok.vanishes tab_ready (by decide +kernel)

theorem r607_vanishes :
    (tab.r607.full K N tab).Vanishes bad value :=
  r607_ok.vanishes tab_ready (by decide +kernel)

theorem r608_vanishes :
    (tab.r608.full K N tab).Vanishes bad value :=
  r608_ok.vanishes tab_ready (by decide +kernel)

theorem r609_vanishes :
    (tab.r609.full K N tab).Vanishes bad value :=
  r609_ok.vanishes tab_ready (by decide +kernel)

theorem r610_vanishes :
    (tab.r610.full K N tab).Vanishes bad value :=
  r610_ok.vanishes tab_ready (by decide +kernel)

theorem r611_vanishes :
    (tab.r611.full K N tab).Vanishes bad value :=
  r611_ok.vanishes tab_ready (by decide +kernel)

theorem r612_vanishes :
    (tab.r612.full K N tab).Vanishes bad value :=
  r612_ok.vanishes tab_ready (by decide +kernel)

theorem r613_vanishes :
    (tab.r613.full K N tab).Vanishes bad value :=
  r613_ok.vanishes tab_ready (by decide +kernel)

theorem r614_vanishes :
    (tab.r614.full K N tab).Vanishes bad value :=
  r614_ok.vanishes tab_ready (by decide +kernel)

theorem r615_vanishes :
    (tab.r615.full K N tab).Vanishes bad value :=
  r615_ok.vanishes tab_ready (by decide +kernel)

theorem r618_vanishes :
    (tab.r618.full K N tab).Vanishes bad value :=
  r618_ok.vanishes tab_ready (by decide +kernel)

theorem r622_vanishes :
    (tab.r622.full K N tab).Vanishes bad value :=
  r622_ok.vanishes tab_ready (by decide +kernel)

theorem r625_vanishes :
    (tab.r625.full K N tab).Vanishes bad value :=
  r625_ok.vanishes tab_ready (by decide +kernel)

theorem r626_vanishes :
    (tab.r626.full K N tab).Vanishes bad value :=
  r626_ok.vanishes tab_ready (by decide +kernel)

theorem r627_vanishes :
    (tab.r627.full K N tab).Vanishes bad value :=
  r627_ok.vanishes tab_ready (by decide +kernel)

theorem r628_vanishes :
    (tab.r628.full K N tab).Vanishes bad value :=
  r628_ok.vanishes tab_ready (by decide +kernel)

theorem r629_vanishes :
    (tab.r629.full K N tab).Vanishes bad value :=
  r629_ok.vanishes tab_ready (by decide +kernel)

theorem r632_vanishes :
    (tab.r632.full K N tab).Vanishes bad value :=
  r632_ok.vanishes tab_ready (by decide +kernel)

theorem r633_vanishes :
    (tab.r633.full K N tab).Vanishes bad value :=
  r633_ok.vanishes tab_ready (by decide +kernel)

theorem r636_vanishes :
    (tab.r636.full K N tab).Vanishes bad value :=
  r636_ok.vanishes tab_ready (by decide +kernel)

theorem r637_vanishes :
    (tab.r637.full K N tab).Vanishes bad value :=
  r637_ok.vanishes tab_ready (by decide +kernel)

theorem r638_vanishes :
    (tab.r638.full K N tab).Vanishes bad value :=
  r638_ok.vanishes tab_ready (by decide +kernel)

theorem r639_vanishes :
    (tab.r639.full K N tab).Vanishes bad value :=
  r639_ok.vanishes tab_ready (by decide +kernel)

theorem r640_vanishes :
    (tab.r640.full K N tab).Vanishes bad value :=
  r640_ok.vanishes tab_ready (by decide +kernel)

theorem r641_vanishes :
    (tab.r641.full K N tab).Vanishes bad value :=
  r641_ok.vanishes tab_ready (by decide +kernel)

theorem r642_vanishes :
    (tab.r642.full K N tab).Vanishes bad value :=
  r642_ok.vanishes tab_ready (by decide +kernel)

theorem r643_vanishes :
    (tab.r643.full K N tab).Vanishes bad value :=
  r643_ok.vanishes tab_ready (by decide +kernel)

theorem r645_vanishes :
    (tab.r645.full K N tab).Vanishes bad value :=
  r645_ok.vanishes tab_ready (by decide +kernel)

theorem r646_vanishes :
    (tab.r646.full K N tab).Vanishes bad value :=
  r646_ok.vanishes tab_ready (by decide +kernel)

theorem r648_vanishes :
    (tab.r648.full K N tab).Vanishes bad value :=
  r648_ok.vanishes tab_ready (by decide +kernel)

theorem r649_vanishes :
    (tab.r649.full K N tab).Vanishes bad value :=
  r649_ok.vanishes tab_ready (by decide +kernel)

theorem r650_vanishes :
    (tab.r650.full K N tab).Vanishes bad value :=
  r650_ok.vanishes tab_ready (by decide +kernel)

theorem r653_vanishes :
    (tab.r653.full K N tab).Vanishes bad value :=
  r653_ok.vanishes tab_ready (by decide +kernel)

theorem r657_vanishes :
    (tab.r657.full K N tab).Vanishes bad value :=
  r657_ok.vanishes tab_ready (by decide +kernel)

theorem r662_vanishes :
    (tab.r662.full K N tab).Vanishes bad value :=
  r662_ok.vanishes tab_ready (by decide +kernel)

theorem r663_vanishes :
    (tab.r663.full K N tab).Vanishes bad value :=
  r663_ok.vanishes tab_ready (by decide +kernel)

theorem r664_vanishes :
    (tab.r664.full K N tab).Vanishes bad value :=
  r664_ok.vanishes tab_ready (by decide +kernel)

theorem r665_vanishes :
    (tab.r665.full K N tab).Vanishes bad value :=
  r665_ok.vanishes tab_ready (by decide +kernel)

theorem r666_vanishes :
    (tab.r666.full K N tab).Vanishes bad value :=
  r666_ok.vanishes tab_ready (by decide +kernel)

theorem r667_vanishes :
    (tab.r667.full K N tab).Vanishes bad value :=
  r667_ok.vanishes tab_ready (by decide +kernel)

theorem r668_vanishes :
    (tab.r668.full K N tab).Vanishes bad value :=
  r668_ok.vanishes tab_ready (by decide +kernel)

theorem r669_vanishes :
    (tab.r669.full K N tab).Vanishes bad value :=
  r669_ok.vanishes tab_ready (by decide +kernel)

theorem r670_vanishes :
    (tab.r670.full K N tab).Vanishes bad value :=
  r670_ok.vanishes tab_ready (by decide +kernel)

theorem r671_vanishes :
    (tab.r671.full K N tab).Vanishes bad value :=
  r671_ok.vanishes tab_ready (by decide +kernel)

theorem r672_vanishes :
    (tab.r672.full K N tab).Vanishes bad value :=
  r672_ok.vanishes tab_ready (by decide +kernel)

theorem r673_vanishes :
    (tab.r673.full K N tab).Vanishes bad value :=
  r673_ok.vanishes tab_ready (by decide +kernel)

theorem r676_vanishes :
    (tab.r676.full K N tab).Vanishes bad value :=
  r676_ok.vanishes tab_ready (by decide +kernel)

theorem r677_vanishes :
    (tab.r677.full K N tab).Vanishes bad value :=
  r677_ok.vanishes tab_ready (by decide +kernel)

theorem r679_vanishes :
    (tab.r679.full K N tab).Vanishes bad value :=
  r679_ok.vanishes tab_ready (by decide +kernel)

theorem r680_vanishes :
    (tab.r680.full K N tab).Vanishes bad value :=
  r680_ok.vanishes tab_ready (by decide +kernel)

theorem r682_vanishes :
    (tab.r682.full K N tab).Vanishes bad value :=
  r682_ok.vanishes tab_ready (by decide +kernel)

theorem r683_vanishes :
    (tab.r683.full K N tab).Vanishes bad value :=
  r683_ok.vanishes tab_ready (by decide +kernel)

theorem r684_vanishes :
    (tab.r684.full K N tab).Vanishes bad value :=
  r684_ok.vanishes tab_ready (by decide +kernel)

theorem r687_vanishes :
    (tab.r687.full K N tab).Vanishes bad value :=
  r687_ok.vanishes tab_ready (by decide +kernel)

theorem r688_vanishes :
    (tab.r688.full K N tab).Vanishes bad value :=
  r688_ok.vanishes tab_ready (by decide +kernel)

theorem r690_vanishes :
    (tab.r690.full K N tab).Vanishes bad value :=
  r690_ok.vanishes tab_ready (by decide +kernel)

theorem r694_vanishes :
    (tab.r694.full K N tab).Vanishes bad value :=
  r694_ok.vanishes tab_ready (by decide +kernel)

theorem r696_vanishes :
    (tab.r696.full K N tab).Vanishes bad value :=
  r696_ok.vanishes tab_ready (by decide +kernel)

theorem r698_vanishes :
    (tab.r698.full K N tab).Vanishes bad value :=
  r698_ok.vanishes tab_ready (by decide +kernel)

theorem r701_vanishes :
    (tab.r701.full K N tab).Vanishes bad value :=
  r701_ok.vanishes tab_ready (by decide +kernel)

theorem r702_vanishes :
    (tab.r702.full K N tab).Vanishes bad value :=
  r702_ok.vanishes tab_ready (by decide +kernel)

theorem r703_vanishes :
    (tab.r703.full K N tab).Vanishes bad value :=
  r703_ok.vanishes tab_ready (by decide +kernel)

theorem r704_vanishes :
    (tab.r704.full K N tab).Vanishes bad value :=
  r704_ok.vanishes tab_ready (by decide +kernel)

theorem r705_vanishes :
    (tab.r705.full K N tab).Vanishes bad value :=
  r705_ok.vanishes tab_ready (by decide +kernel)

theorem r706_vanishes :
    (tab.r706.full K N tab).Vanishes bad value :=
  r706_ok.vanishes tab_ready (by decide +kernel)

theorem r707_vanishes :
    (tab.r707.full K N tab).Vanishes bad value :=
  r707_ok.vanishes tab_ready (by decide +kernel)

theorem r708_vanishes :
    (tab.r708.full K N tab).Vanishes bad value :=
  r708_ok.vanishes tab_ready (by decide +kernel)

theorem r709_vanishes :
    (tab.r709.full K N tab).Vanishes bad value :=
  r709_ok.vanishes tab_ready (by decide +kernel)

theorem r710_vanishes :
    (tab.r710.full K N tab).Vanishes bad value :=
  r710_ok.vanishes tab_ready (by decide +kernel)

theorem r711_vanishes :
    (tab.r711.full K N tab).Vanishes bad value :=
  r711_ok.vanishes tab_ready (by decide +kernel)

theorem r712_vanishes :
    (tab.r712.full K N tab).Vanishes bad value :=
  r712_ok.vanishes tab_ready (by decide +kernel)

theorem r713_vanishes :
    (tab.r713.full K N tab).Vanishes bad value :=
  r713_ok.vanishes tab_ready (by decide +kernel)

theorem r715_vanishes :
    (tab.r715.full K N tab).Vanishes bad value :=
  r715_ok.vanishes tab_ready (by decide +kernel)

end QED.FourLoop.LoopC.NumC.System
