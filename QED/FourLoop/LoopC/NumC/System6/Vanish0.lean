/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System6.Ready
public import QED.FourLoop.LoopC.NumC.System6.Rows0
public import QED.FourLoop.LoopC.NumC.System6.Rows1
public import QED.FourLoop.LoopC.NumC.System6.Rows2
public import QED.FourLoop.LoopC.NumC.System6.Rows3
public import QED.FourLoop.LoopC.NumC.System6.Rows4

/-!
# The relations of the certificates at `d = 4`, part 0

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopC.NumC.System6

variable {bad : Finset ℝ}

theorem d24_vanishes :
    (tab.d24.full K N tab).Vanishes bad value :=
  d24_ok.vanishes tab_ready (by decide +kernel)

theorem d30_vanishes :
    (tab.d30.full K N tab).Vanishes bad value :=
  d30_ok.vanishes tab_ready (by decide +kernel)

theorem d35_vanishes :
    (tab.d35.full K N tab).Vanishes bad value :=
  d35_ok.vanishes tab_ready (by decide +kernel)

theorem d36_vanishes :
    (tab.d36.full K N tab).Vanishes bad value :=
  d36_ok.vanishes tab_ready (by decide +kernel)

theorem d38_vanishes :
    (tab.d38.full K N tab).Vanishes bad value :=
  d38_ok.vanishes tab_ready (by decide +kernel)

theorem d42_vanishes :
    (tab.d42.full K N tab).Vanishes bad value :=
  d42_ok.vanishes tab_ready (by decide +kernel)

theorem d52_vanishes :
    (tab.d52.full K N tab).Vanishes bad value :=
  d52_ok.vanishes tab_ready (by decide +kernel)

theorem d58_vanishes :
    (tab.d58.full K N tab).Vanishes bad value :=
  d58_ok.vanishes tab_ready (by decide +kernel)

theorem d63_vanishes :
    (tab.d63.full K N tab).Vanishes bad value :=
  d63_ok.vanishes tab_ready (by decide +kernel)

theorem d64_vanishes :
    (tab.d64.full K N tab).Vanishes bad value :=
  d64_ok.vanishes tab_ready (by decide +kernel)

theorem d66_vanishes :
    (tab.d66.full K N tab).Vanishes bad value :=
  d66_ok.vanishes tab_ready (by decide +kernel)

theorem d67_vanishes :
    (tab.d67.full K N tab).Vanishes bad value :=
  d67_ok.vanishes tab_ready (by decide +kernel)

theorem d70_vanishes :
    (tab.d70.full K N tab).Vanishes bad value :=
  d70_ok.vanishes tab_ready (by decide +kernel)

theorem d81_vanishes :
    (tab.d81.full K N tab).Vanishes bad value :=
  d81_ok.vanishes tab_ready (by decide +kernel)

theorem d94_vanishes :
    (tab.d94.full K N tab).Vanishes bad value :=
  d94_ok.vanishes tab_ready (by decide +kernel)

theorem d112_vanishes :
    (tab.d112.full K N tab).Vanishes bad value :=
  d112_ok.vanishes tab_ready (by decide +kernel)

theorem d115_vanishes :
    (tab.d115.full K N tab).Vanishes bad value :=
  d115_ok.vanishes tab_ready (by decide +kernel)

theorem d127_vanishes :
    (tab.d127.full K N tab).Vanishes bad value :=
  d127_ok.vanishes tab_ready (by decide +kernel)

theorem d128_vanishes :
    (tab.d128.full K N tab).Vanishes bad value :=
  d128_ok.vanishes tab_ready (by decide +kernel)

theorem d133_vanishes :
    (tab.d133.full K N tab).Vanishes bad value :=
  d133_ok.vanishes tab_ready (by decide +kernel)

theorem d140_vanishes :
    (tab.d140.full K N tab).Vanishes bad value :=
  d140_ok.vanishes tab_ready (by decide +kernel)

theorem d145_vanishes :
    (tab.d145.full K N tab).Vanishes bad value :=
  d145_ok.vanishes tab_ready (by decide +kernel)

theorem d147_vanishes :
    (tab.d147.full K N tab).Vanishes bad value :=
  d147_ok.vanishes tab_ready (by decide +kernel)

theorem d149_vanishes :
    (tab.d149.full K N tab).Vanishes bad value :=
  d149_ok.vanishes tab_ready (by decide +kernel)

theorem d174_vanishes :
    (tab.d174.full K N tab).Vanishes bad value :=
  d174_ok.vanishes tab_ready (by decide +kernel)

theorem d176_vanishes :
    (tab.d176.full K N tab).Vanishes bad value :=
  d176_ok.vanishes tab_ready (by decide +kernel)

theorem d178_vanishes :
    (tab.d178.full K N tab).Vanishes bad value :=
  d178_ok.vanishes tab_ready (by decide +kernel)

theorem r8_vanishes :
    (tab.r8.full K N tab).Vanishes bad value :=
  r8_ok.vanishes tab_ready (by decide +kernel)

theorem r32_vanishes :
    (tab.r32.full K N tab).Vanishes bad value :=
  r32_ok.vanishes tab_ready (by decide +kernel)

theorem r39_vanishes :
    (tab.r39.full K N tab).Vanishes bad value :=
  r39_ok.vanishes tab_ready (by decide +kernel)

theorem r62_vanishes :
    (tab.r62.full K N tab).Vanishes bad value :=
  r62_ok.vanishes tab_ready (by decide +kernel)

theorem r91_vanishes :
    (tab.r91.full K N tab).Vanishes bad value :=
  r91_ok.vanishes tab_ready (by decide +kernel)

theorem r105_vanishes :
    (tab.r105.full K N tab).Vanishes bad value :=
  r105_ok.vanishes tab_ready (by decide +kernel)

theorem r111_vanishes :
    (tab.r111.full K N tab).Vanishes bad value :=
  r111_ok.vanishes tab_ready (by decide +kernel)

theorem r132_vanishes :
    (tab.r132.full K N tab).Vanishes bad value :=
  r132_ok.vanishes tab_ready (by decide +kernel)

theorem r148_vanishes :
    (tab.r148.full K N tab).Vanishes bad value :=
  r148_ok.vanishes tab_ready (by decide +kernel)

theorem r1493_vanishes :
    (tab.r1493.full K N tab).Vanishes bad value :=
  r1493_ok.vanishes tab_ready (by decide +kernel)

theorem r1507_vanishes :
    (tab.r1507.full K N tab).Vanishes bad value :=
  r1507_ok.vanishes tab_ready (by decide +kernel)

theorem r1768_vanishes :
    (tab.r1768.full K N tab).Vanishes bad value :=
  r1768_ok.vanishes tab_ready (by decide +kernel)

theorem r1791_vanishes :
    (tab.r1791.full K N tab).Vanishes bad value :=
  r1791_ok.vanishes tab_ready (by decide +kernel)

theorem r1799_vanishes :
    (tab.r1799.full K N tab).Vanishes bad value :=
  r1799_ok.vanishes tab_ready (by decide +kernel)

theorem r1827_vanishes :
    (tab.r1827.full K N tab).Vanishes bad value :=
  r1827_ok.vanishes tab_ready (by decide +kernel)

theorem r1834_vanishes :
    (tab.r1834.full K N tab).Vanishes bad value :=
  r1834_ok.vanishes tab_ready (by decide +kernel)

theorem r1841_vanishes :
    (tab.r1841.full K N tab).Vanishes bad value :=
  r1841_ok.vanishes tab_ready (by decide +kernel)

theorem r2904_vanishes :
    (tab.r2904.full K N tab).Vanishes bad value :=
  r2904_ok.vanishes tab_ready (by decide +kernel)

theorem r3055_vanishes :
    (tab.r3055.full K N tab).Vanishes bad value :=
  r3055_ok.vanishes tab_ready (by decide +kernel)

theorem r3057_vanishes :
    (tab.r3057.full K N tab).Vanishes bad value :=
  r3057_ok.vanishes tab_ready (by decide +kernel)

theorem r3076_vanishes :
    (tab.r3076.full K N tab).Vanishes bad value :=
  r3076_ok.vanishes tab_ready (by decide +kernel)

theorem r3106_vanishes :
    (tab.r3106.full K N tab).Vanishes bad value :=
  r3106_ok.vanishes tab_ready (by decide +kernel)

theorem r3134_vanishes :
    (tab.r3134.full K N tab).Vanishes bad value :=
  r3134_ok.vanishes tab_ready (by decide +kernel)

theorem r3182_vanishes :
    (tab.r3182.full K N tab).Vanishes bad value :=
  r3182_ok.vanishes tab_ready (by decide +kernel)

theorem r3388_vanishes :
    (tab.r3388.full K N tab).Vanishes bad value :=
  r3388_ok.vanishes tab_ready (by decide +kernel)

theorem r3389_vanishes :
    (tab.r3389.full K N tab).Vanishes bad value :=
  r3389_ok.vanishes tab_ready (by decide +kernel)

theorem r3410_vanishes :
    (tab.r3410.full K N tab).Vanishes bad value :=
  r3410_ok.vanishes tab_ready (by decide +kernel)

theorem r3430_vanishes :
    (tab.r3430.full K N tab).Vanishes bad value :=
  r3430_ok.vanishes tab_ready (by decide +kernel)

theorem r3436_vanishes :
    (tab.r3436.full K N tab).Vanishes bad value :=
  r3436_ok.vanishes tab_ready (by decide +kernel)

theorem r3466_vanishes :
    (tab.r3466.full K N tab).Vanishes bad value :=
  r3466_ok.vanishes tab_ready (by decide +kernel)

theorem r3522_vanishes :
    (tab.r3522.full K N tab).Vanishes bad value :=
  r3522_ok.vanishes tab_ready (by decide +kernel)

theorem r3551_vanishes :
    (tab.r3551.full K N tab).Vanishes bad value :=
  r3551_ok.vanishes tab_ready (by decide +kernel)

theorem r3556_vanishes :
    (tab.r3556.full K N tab).Vanishes bad value :=
  r3556_ok.vanishes tab_ready (by decide +kernel)

theorem r3560_vanishes :
    (tab.r3560.full K N tab).Vanishes bad value :=
  r3560_ok.vanishes tab_ready (by decide +kernel)

theorem r3561_vanishes :
    (tab.r3561.full K N tab).Vanishes bad value :=
  r3561_ok.vanishes tab_ready (by decide +kernel)

theorem r3635_vanishes :
    (tab.r3635.full K N tab).Vanishes bad value :=
  r3635_ok.vanishes tab_ready (by decide +kernel)

theorem r3679_vanishes :
    (tab.r3679.full K N tab).Vanishes bad value :=
  r3679_ok.vanishes tab_ready (by decide +kernel)

theorem r3740_vanishes :
    (tab.r3740.full K N tab).Vanishes bad value :=
  r3740_ok.vanishes tab_ready (by decide +kernel)

theorem r3743_vanishes :
    (tab.r3743.full K N tab).Vanishes bad value :=
  r3743_ok.vanishes tab_ready (by decide +kernel)

theorem r3767_vanishes :
    (tab.r3767.full K N tab).Vanishes bad value :=
  r3767_ok.vanishes tab_ready (by decide +kernel)

theorem r3821_vanishes :
    (tab.r3821.full K N tab).Vanishes bad value :=
  r3821_ok.vanishes tab_ready (by decide +kernel)

theorem r4055_vanishes :
    (tab.r4055.full K N tab).Vanishes bad value :=
  r4055_ok.vanishes tab_ready (by decide +kernel)

theorem r4059_vanishes :
    (tab.r4059.full K N tab).Vanishes bad value :=
  r4059_ok.vanishes tab_ready (by decide +kernel)

theorem r4212_vanishes :
    (tab.r4212.full K N tab).Vanishes bad value :=
  r4212_ok.vanishes tab_ready (by decide +kernel)

theorem r4223_vanishes :
    (tab.r4223.full K N tab).Vanishes bad value :=
  r4223_ok.vanishes tab_ready (by decide +kernel)

theorem r4268_vanishes :
    (tab.r4268.full K N tab).Vanishes bad value :=
  r4268_ok.vanishes tab_ready (by decide +kernel)

theorem r4370_vanishes :
    (tab.r4370.full K N tab).Vanishes bad value :=
  r4370_ok.vanishes tab_ready (by decide +kernel)

theorem r4445_vanishes :
    (tab.r4445.full K N tab).Vanishes bad value :=
  r4445_ok.vanishes tab_ready (by decide +kernel)

theorem r4446_vanishes :
    (tab.r4446.full K N tab).Vanishes bad value :=
  r4446_ok.vanishes tab_ready (by decide +kernel)

theorem r4479_vanishes :
    (tab.r4479.full K N tab).Vanishes bad value :=
  r4479_ok.vanishes tab_ready (by decide +kernel)

theorem r4512_vanishes :
    (tab.r4512.full K N tab).Vanishes bad value :=
  r4512_ok.vanishes tab_ready (by decide +kernel)

theorem r4524_vanishes :
    (tab.r4524.full K N tab).Vanishes bad value :=
  r4524_ok.vanishes tab_ready (by decide +kernel)

theorem r4537_vanishes :
    (tab.r4537.full K N tab).Vanishes bad value :=
  r4537_ok.vanishes tab_ready (by decide +kernel)

theorem r4542_vanishes :
    (tab.r4542.full K N tab).Vanishes bad value :=
  r4542_ok.vanishes tab_ready (by decide +kernel)

theorem r4543_vanishes :
    (tab.r4543.full K N tab).Vanishes bad value :=
  r4543_ok.vanishes tab_ready (by decide +kernel)

theorem r4545_vanishes :
    (tab.r4545.full K N tab).Vanishes bad value :=
  r4545_ok.vanishes tab_ready (by decide +kernel)

theorem r4547_vanishes :
    (tab.r4547.full K N tab).Vanishes bad value :=
  r4547_ok.vanishes tab_ready (by decide +kernel)

theorem r4549_vanishes :
    (tab.r4549.full K N tab).Vanishes bad value :=
  r4549_ok.vanishes tab_ready (by decide +kernel)

theorem r4551_vanishes :
    (tab.r4551.full K N tab).Vanishes bad value :=
  r4551_ok.vanishes tab_ready (by decide +kernel)

theorem r4553_vanishes :
    (tab.r4553.full K N tab).Vanishes bad value :=
  r4553_ok.vanishes tab_ready (by decide +kernel)

theorem r4570_vanishes :
    (tab.r4570.full K N tab).Vanishes bad value :=
  r4570_ok.vanishes tab_ready (by decide +kernel)

theorem r4573_vanishes :
    (tab.r4573.full K N tab).Vanishes bad value :=
  r4573_ok.vanishes tab_ready (by decide +kernel)

theorem r4575_vanishes :
    (tab.r4575.full K N tab).Vanishes bad value :=
  r4575_ok.vanishes tab_ready (by decide +kernel)

theorem r4576_vanishes :
    (tab.r4576.full K N tab).Vanishes bad value :=
  r4576_ok.vanishes tab_ready (by decide +kernel)

theorem r4578_vanishes :
    (tab.r4578.full K N tab).Vanishes bad value :=
  r4578_ok.vanishes tab_ready (by decide +kernel)

theorem r4590_vanishes :
    (tab.r4590.full K N tab).Vanishes bad value :=
  r4590_ok.vanishes tab_ready (by decide +kernel)

theorem r4591_vanishes :
    (tab.r4591.full K N tab).Vanishes bad value :=
  r4591_ok.vanishes tab_ready (by decide +kernel)

theorem r4604_vanishes :
    (tab.r4604.full K N tab).Vanishes bad value :=
  r4604_ok.vanishes tab_ready (by decide +kernel)

theorem r4606_vanishes :
    (tab.r4606.full K N tab).Vanishes bad value :=
  r4606_ok.vanishes tab_ready (by decide +kernel)

theorem r4614_vanishes :
    (tab.r4614.full K N tab).Vanishes bad value :=
  r4614_ok.vanishes tab_ready (by decide +kernel)

theorem r4619_vanishes :
    (tab.r4619.full K N tab).Vanishes bad value :=
  r4619_ok.vanishes tab_ready (by decide +kernel)

theorem r4629_vanishes :
    (tab.r4629.full K N tab).Vanishes bad value :=
  r4629_ok.vanishes tab_ready (by decide +kernel)

theorem r4630_vanishes :
    (tab.r4630.full K N tab).Vanishes bad value :=
  r4630_ok.vanishes tab_ready (by decide +kernel)

theorem r4632_vanishes :
    (tab.r4632.full K N tab).Vanishes bad value :=
  r4632_ok.vanishes tab_ready (by decide +kernel)

theorem r4633_vanishes :
    (tab.r4633.full K N tab).Vanishes bad value :=
  r4633_ok.vanishes tab_ready (by decide +kernel)

theorem r4634_vanishes :
    (tab.r4634.full K N tab).Vanishes bad value :=
  r4634_ok.vanishes tab_ready (by decide +kernel)

theorem r4635_vanishes :
    (tab.r4635.full K N tab).Vanishes bad value :=
  r4635_ok.vanishes tab_ready (by decide +kernel)

theorem r4638_vanishes :
    (tab.r4638.full K N tab).Vanishes bad value :=
  r4638_ok.vanishes tab_ready (by decide +kernel)

theorem r4639_vanishes :
    (tab.r4639.full K N tab).Vanishes bad value :=
  r4639_ok.vanishes tab_ready (by decide +kernel)

theorem r4642_vanishes :
    (tab.r4642.full K N tab).Vanishes bad value :=
  r4642_ok.vanishes tab_ready (by decide +kernel)

theorem r4643_vanishes :
    (tab.r4643.full K N tab).Vanishes bad value :=
  r4643_ok.vanishes tab_ready (by decide +kernel)

theorem r4645_vanishes :
    (tab.r4645.full K N tab).Vanishes bad value :=
  r4645_ok.vanishes tab_ready (by decide +kernel)

theorem r4650_vanishes :
    (tab.r4650.full K N tab).Vanishes bad value :=
  r4650_ok.vanishes tab_ready (by decide +kernel)

theorem r4653_vanishes :
    (tab.r4653.full K N tab).Vanishes bad value :=
  r4653_ok.vanishes tab_ready (by decide +kernel)

theorem r4654_vanishes :
    (tab.r4654.full K N tab).Vanishes bad value :=
  r4654_ok.vanishes tab_ready (by decide +kernel)

theorem r4655_vanishes :
    (tab.r4655.full K N tab).Vanishes bad value :=
  r4655_ok.vanishes tab_ready (by decide +kernel)

theorem r4656_vanishes :
    (tab.r4656.full K N tab).Vanishes bad value :=
  r4656_ok.vanishes tab_ready (by decide +kernel)

theorem r4657_vanishes :
    (tab.r4657.full K N tab).Vanishes bad value :=
  r4657_ok.vanishes tab_ready (by decide +kernel)

theorem r4658_vanishes :
    (tab.r4658.full K N tab).Vanishes bad value :=
  r4658_ok.vanishes tab_ready (by decide +kernel)

theorem r4663_vanishes :
    (tab.r4663.full K N tab).Vanishes bad value :=
  r4663_ok.vanishes tab_ready (by decide +kernel)

theorem r4666_vanishes :
    (tab.r4666.full K N tab).Vanishes bad value :=
  r4666_ok.vanishes tab_ready (by decide +kernel)

theorem x732_vanishes :
    (tab.x732.full K N tab).Vanishes bad value :=
  x732_ok.vanishes tab_ready (by decide +kernel)

theorem x733_vanishes :
    (tab.x733.full K N tab).Vanishes bad value :=
  x733_ok.vanishes tab_ready (by decide +kernel)

theorem x734_vanishes :
    (tab.x734.full K N tab).Vanishes bad value :=
  x734_ok.vanishes tab_ready (by decide +kernel)

theorem x735_vanishes :
    (tab.x735.full K N tab).Vanishes bad value :=
  x735_ok.vanishes tab_ready (by decide +kernel)

theorem x736_vanishes :
    (tab.x736.full K N tab).Vanishes bad value :=
  x736_ok.vanishes tab_ready (by decide +kernel)

theorem x737_vanishes :
    (tab.x737.full K N tab).Vanishes bad value :=
  x737_ok.vanishes tab_ready (by decide +kernel)

theorem x738_vanishes :
    (tab.x738.full K N tab).Vanishes bad value :=
  x738_ok.vanishes tab_ready (by decide +kernel)

theorem x739_vanishes :
    (tab.x739.full K N tab).Vanishes bad value :=
  x739_ok.vanishes tab_ready (by decide +kernel)

theorem x740_vanishes :
    (tab.x740.full K N tab).Vanishes bad value :=
  x740_ok.vanishes tab_ready (by decide +kernel)

theorem x741_vanishes :
    (tab.x741.full K N tab).Vanishes bad value :=
  x741_ok.vanishes tab_ready (by decide +kernel)

theorem x742_vanishes :
    (tab.x742.full K N tab).Vanishes bad value :=
  x742_ok.vanishes tab_ready (by decide +kernel)

theorem x743_vanishes :
    (tab.x743.full K N tab).Vanishes bad value :=
  x743_ok.vanishes tab_ready (by decide +kernel)

theorem x744_vanishes :
    (tab.x744.full K N tab).Vanishes bad value :=
  x744_ok.vanishes tab_ready (by decide +kernel)

theorem x745_vanishes :
    (tab.x745.full K N tab).Vanishes bad value :=
  x745_ok.vanishes tab_ready (by decide +kernel)

theorem x746_vanishes :
    (tab.x746.full K N tab).Vanishes bad value :=
  x746_ok.vanishes tab_ready (by decide +kernel)

theorem x747_vanishes :
    (tab.x747.full K N tab).Vanishes bad value :=
  x747_ok.vanishes tab_ready (by decide +kernel)

theorem x748_vanishes :
    (tab.x748.full K N tab).Vanishes bad value :=
  x748_ok.vanishes tab_ready (by decide +kernel)

theorem x749_vanishes :
    (tab.x749.full K N tab).Vanishes bad value :=
  x749_ok.vanishes tab_ready (by decide +kernel)

theorem x750_vanishes :
    (tab.x750.full K N tab).Vanishes bad value :=
  x750_ok.vanishes tab_ready (by decide +kernel)

theorem x751_vanishes :
    (tab.x751.full K N tab).Vanishes bad value :=
  x751_ok.vanishes tab_ready (by decide +kernel)

theorem x752_vanishes :
    (tab.x752.full K N tab).Vanishes bad value :=
  x752_ok.vanishes tab_ready (by decide +kernel)

theorem x753_vanishes :
    (tab.x753.full K N tab).Vanishes bad value :=
  x753_ok.vanishes tab_ready (by decide +kernel)

theorem x754_vanishes :
    (tab.x754.full K N tab).Vanishes bad value :=
  x754_ok.vanishes tab_ready (by decide +kernel)

theorem x755_vanishes :
    (tab.x755.full K N tab).Vanishes bad value :=
  x755_ok.vanishes tab_ready (by decide +kernel)

theorem x756_vanishes :
    (tab.x756.full K N tab).Vanishes bad value :=
  x756_ok.vanishes tab_ready (by decide +kernel)

theorem x757_vanishes :
    (tab.x757.full K N tab).Vanishes bad value :=
  x757_ok.vanishes tab_ready (by decide +kernel)

theorem x758_vanishes :
    (tab.x758.full K N tab).Vanishes bad value :=
  x758_ok.vanishes tab_ready (by decide +kernel)

theorem x759_vanishes :
    (tab.x759.full K N tab).Vanishes bad value :=
  x759_ok.vanishes tab_ready (by decide +kernel)

theorem x760_vanishes :
    (tab.x760.full K N tab).Vanishes bad value :=
  x760_ok.vanishes tab_ready (by decide +kernel)

theorem x761_vanishes :
    (tab.x761.full K N tab).Vanishes bad value :=
  x761_ok.vanishes tab_ready (by decide +kernel)

theorem x762_vanishes :
    (tab.x762.full K N tab).Vanishes bad value :=
  x762_ok.vanishes tab_ready (by decide +kernel)

theorem x763_vanishes :
    (tab.x763.full K N tab).Vanishes bad value :=
  x763_ok.vanishes tab_ready (by decide +kernel)

theorem x764_vanishes :
    (tab.x764.full K N tab).Vanishes bad value :=
  x764_ok.vanishes tab_ready (by decide +kernel)

theorem x765_vanishes :
    (tab.x765.full K N tab).Vanishes bad value :=
  x765_ok.vanishes tab_ready (by decide +kernel)

theorem x766_vanishes :
    (tab.x766.full K N tab).Vanishes bad value :=
  x766_ok.vanishes tab_ready (by decide +kernel)

theorem x767_vanishes :
    (tab.x767.full K N tab).Vanishes bad value :=
  x767_ok.vanishes tab_ready (by decide +kernel)

theorem x768_vanishes :
    (tab.x768.full K N tab).Vanishes bad value :=
  x768_ok.vanishes tab_ready (by decide +kernel)

theorem x769_vanishes :
    (tab.x769.full K N tab).Vanishes bad value :=
  x769_ok.vanishes tab_ready (by decide +kernel)

theorem x770_vanishes :
    (tab.x770.full K N tab).Vanishes bad value :=
  x770_ok.vanishes tab_ready (by decide +kernel)

theorem x771_vanishes :
    (tab.x771.full K N tab).Vanishes bad value :=
  x771_ok.vanishes tab_ready (by decide +kernel)

theorem x772_vanishes :
    (tab.x772.full K N tab).Vanishes bad value :=
  x772_ok.vanishes tab_ready (by decide +kernel)

theorem x774_vanishes :
    (tab.x774.full K N tab).Vanishes bad value :=
  x774_ok.vanishes tab_ready (by decide +kernel)

theorem x775_vanishes :
    (tab.x775.full K N tab).Vanishes bad value :=
  x775_ok.vanishes tab_ready (by decide +kernel)

theorem x776_vanishes :
    (tab.x776.full K N tab).Vanishes bad value :=
  x776_ok.vanishes tab_ready (by decide +kernel)

theorem x773_vanishes :
    (big.x773.full K N big).Vanishes bad value :=
  x773_ok.vanishes big_ready (by decide +kernel)

theorem r2939_vanishes :
    (top.r2939.full K N top).Vanishes bad value :=
  r2939_ok.vanishes top_ready (by decide +kernel)

theorem r2898_vanishes :
    (add.r2898.full K N add).Vanishes bad value :=
  r2898_ok.vanishes add_ready (by decide +kernel)

theorem r2934_vanishes :
    (add.r2934.full K N add).Vanishes bad value :=
  r2934_ok.vanishes add_ready (by decide +kernel)

theorem r3232_vanishes :
    (add.r3232.full K N add).Vanishes bad value :=
  r3232_ok.vanishes add_ready (by decide +kernel)

theorem r3572_vanishes :
    (add.r3572.full K N add).Vanishes bad value :=
  r3572_ok.vanishes add_ready (by decide +kernel)

theorem r4554_vanishes :
    (add.r4554.full K N add).Vanishes bad value :=
  r4554_ok.vanishes add_ready (by decide +kernel)

theorem r4631_vanishes :
    (add.r4631.full K N add).Vanishes bad value :=
  r4631_ok.vanishes add_ready (by decide +kernel)

theorem r4636_vanishes :
    (add.r4636.full K N add).Vanishes bad value :=
  r4636_ok.vanishes add_ready (by decide +kernel)

theorem r4637_vanishes :
    (add.r4637.full K N add).Vanishes bad value :=
  r4637_ok.vanishes add_ready (by decide +kernel)

theorem r4644_vanishes :
    (add.r4644.full K N add).Vanishes bad value :=
  r4644_ok.vanishes add_ready (by decide +kernel)

theorem r4667_vanishes :
    (add.r4667.full K N add).Vanishes bad value :=
  r4667_ok.vanishes add_ready (by decide +kernel)

theorem r4668_vanishes :
    (add.r4668.full K N add).Vanishes bad value :=
  r4668_ok.vanishes add_ready (by decide +kernel)

end QED.FourLoop.LoopC.NumC.System6
