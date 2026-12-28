/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.Ready
public import QED.FourLoop.LoopB.NumB.System.Rows1
public import QED.FourLoop.LoopB.NumB.System.Rows2
public import QED.FourLoop.LoopB.NumB.System.Rows3
public import QED.FourLoop.LoopB.NumB.System.Rows4

/-!
# The relations of the certificates at `d = 4`, part 1

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopB.NumB.System

variable {bad : Finset ℝ}

theorem r448_vanishes : (tab.r448.full K N tab).Vanishes bad value :=
  r448_ok.vanishes tab_ready (by decide +kernel)

theorem r453_vanishes : (tab.r453.full K N tab).Vanishes bad value :=
  r453_ok.vanishes tab_ready (by decide +kernel)

theorem r454_vanishes : (tab.r454.full K N tab).Vanishes bad value :=
  r454_ok.vanishes tab_ready (by decide +kernel)

theorem r456_vanishes : (tab.r456.full K N tab).Vanishes bad value :=
  r456_ok.vanishes tab_ready (by decide +kernel)

theorem r458_vanishes : (tab.r458.full K N tab).Vanishes bad value :=
  r458_ok.vanishes tab_ready (by decide +kernel)

theorem r459_vanishes : (tab.r459.full K N tab).Vanishes bad value :=
  r459_ok.vanishes tab_ready (by decide +kernel)

theorem r460_vanishes : (tab.r460.full K N tab).Vanishes bad value :=
  r460_ok.vanishes tab_ready (by decide +kernel)

theorem r461_vanishes : (tab.r461.full K N tab).Vanishes bad value :=
  r461_ok.vanishes tab_ready (by decide +kernel)

theorem r462_vanishes : (tab.r462.full K N tab).Vanishes bad value :=
  r462_ok.vanishes tab_ready (by decide +kernel)

theorem r467_vanishes : (tab.r467.full K N tab).Vanishes bad value :=
  r467_ok.vanishes tab_ready (by decide +kernel)

theorem r481_vanishes : (tab.r481.full K N tab).Vanishes bad value :=
  r481_ok.vanishes tab_ready (by decide +kernel)

theorem r482_vanishes : (tab.r482.full K N tab).Vanishes bad value :=
  r482_ok.vanishes tab_ready (by decide +kernel)

theorem r483_vanishes : (tab.r483.full K N tab).Vanishes bad value :=
  r483_ok.vanishes tab_ready (by decide +kernel)

theorem r484_vanishes : (tab.r484.full K N tab).Vanishes bad value :=
  r484_ok.vanishes tab_ready (by decide +kernel)

theorem r485_vanishes : (tab.r485.full K N tab).Vanishes bad value :=
  r485_ok.vanishes tab_ready (by decide +kernel)

theorem r491_vanishes : (tab.r491.full K N tab).Vanishes bad value :=
  r491_ok.vanishes tab_ready (by decide +kernel)

theorem r497_vanishes : (tab.r497.full K N tab).Vanishes bad value :=
  r497_ok.vanishes tab_ready (by decide +kernel)

theorem r498_vanishes : (tab.r498.full K N tab).Vanishes bad value :=
  r498_ok.vanishes tab_ready (by decide +kernel)

theorem r499_vanishes : (tab.r499.full K N tab).Vanishes bad value :=
  r499_ok.vanishes tab_ready (by decide +kernel)

theorem r500_vanishes : (tab.r500.full K N tab).Vanishes bad value :=
  r500_ok.vanishes tab_ready (by decide +kernel)

theorem r502_vanishes : (tab.r502.full K N tab).Vanishes bad value :=
  r502_ok.vanishes tab_ready (by decide +kernel)

theorem r503_vanishes : (tab.r503.full K N tab).Vanishes bad value :=
  r503_ok.vanishes tab_ready (by decide +kernel)

theorem r506_vanishes : (tab.r506.full K N tab).Vanishes bad value :=
  r506_ok.vanishes tab_ready (by decide +kernel)

theorem r507_vanishes : (tab.r507.full K N tab).Vanishes bad value :=
  r507_ok.vanishes tab_ready (by decide +kernel)

theorem r508_vanishes : (tab.r508.full K N tab).Vanishes bad value :=
  r508_ok.vanishes tab_ready (by decide +kernel)

theorem r510_vanishes : (tab.r510.full K N tab).Vanishes bad value :=
  r510_ok.vanishes tab_ready (by decide +kernel)

theorem r511_vanishes : (tab.r511.full K N tab).Vanishes bad value :=
  r511_ok.vanishes tab_ready (by decide +kernel)

theorem r512_vanishes : (tab.r512.full K N tab).Vanishes bad value :=
  r512_ok.vanishes tab_ready (by decide +kernel)

theorem r513_vanishes : (tab.r513.full K N tab).Vanishes bad value :=
  r513_ok.vanishes tab_ready (by decide +kernel)

theorem r515_vanishes : (tab.r515.full K N tab).Vanishes bad value :=
  r515_ok.vanishes tab_ready (by decide +kernel)

theorem r517_vanishes : (tab.r517.full K N tab).Vanishes bad value :=
  r517_ok.vanishes tab_ready (by decide +kernel)

theorem r518_vanishes : (tab.r518.full K N tab).Vanishes bad value :=
  r518_ok.vanishes tab_ready (by decide +kernel)

theorem r520_vanishes : (tab.r520.full K N tab).Vanishes bad value :=
  r520_ok.vanishes tab_ready (by decide +kernel)

theorem r521_vanishes : (tab.r521.full K N tab).Vanishes bad value :=
  r521_ok.vanishes tab_ready (by decide +kernel)

theorem r522_vanishes : (tab.r522.full K N tab).Vanishes bad value :=
  r522_ok.vanishes tab_ready (by decide +kernel)

theorem r523_vanishes : (tab.r523.full K N tab).Vanishes bad value :=
  r523_ok.vanishes tab_ready (by decide +kernel)

theorem r524_vanishes : (tab.r524.full K N tab).Vanishes bad value :=
  r524_ok.vanishes tab_ready (by decide +kernel)

theorem r525_vanishes : (tab.r525.full K N tab).Vanishes bad value :=
  r525_ok.vanishes tab_ready (by decide +kernel)

theorem r526_vanishes : (tab.r526.full K N tab).Vanishes bad value :=
  r526_ok.vanishes tab_ready (by decide +kernel)

theorem r527_vanishes : (tab.r527.full K N tab).Vanishes bad value :=
  r527_ok.vanishes tab_ready (by decide +kernel)

theorem r529_vanishes : (tab.r529.full K N tab).Vanishes bad value :=
  r529_ok.vanishes tab_ready (by decide +kernel)

theorem r530_vanishes : (tab.r530.full K N tab).Vanishes bad value :=
  r530_ok.vanishes tab_ready (by decide +kernel)

theorem r531_vanishes : (tab.r531.full K N tab).Vanishes bad value :=
  r531_ok.vanishes tab_ready (by decide +kernel)

theorem r532_vanishes : (tab.r532.full K N tab).Vanishes bad value :=
  r532_ok.vanishes tab_ready (by decide +kernel)

theorem r533_vanishes : (tab.r533.full K N tab).Vanishes bad value :=
  r533_ok.vanishes tab_ready (by decide +kernel)

theorem r534_vanishes : (tab.r534.full K N tab).Vanishes bad value :=
  r534_ok.vanishes tab_ready (by decide +kernel)

theorem r535_vanishes : (tab.r535.full K N tab).Vanishes bad value :=
  r535_ok.vanishes tab_ready (by decide +kernel)

theorem r536_vanishes : (tab.r536.full K N tab).Vanishes bad value :=
  r536_ok.vanishes tab_ready (by decide +kernel)

theorem r546_vanishes : (tab.r546.full K N tab).Vanishes bad value :=
  r546_ok.vanishes tab_ready (by decide +kernel)

theorem r547_vanishes : (tab.r547.full K N tab).Vanishes bad value :=
  r547_ok.vanishes tab_ready (by decide +kernel)

theorem r549_vanishes : (tab.r549.full K N tab).Vanishes bad value :=
  r549_ok.vanishes tab_ready (by decide +kernel)

theorem r550_vanishes : (tab.r550.full K N tab).Vanishes bad value :=
  r550_ok.vanishes tab_ready (by decide +kernel)

theorem r552_vanishes : (tab.r552.full K N tab).Vanishes bad value :=
  r552_ok.vanishes tab_ready (by decide +kernel)

theorem r553_vanishes : (tab.r553.full K N tab).Vanishes bad value :=
  r553_ok.vanishes tab_ready (by decide +kernel)

theorem r554_vanishes : (tab.r554.full K N tab).Vanishes bad value :=
  r554_ok.vanishes tab_ready (by decide +kernel)

theorem r555_vanishes : (tab.r555.full K N tab).Vanishes bad value :=
  r555_ok.vanishes tab_ready (by decide +kernel)

theorem r556_vanishes : (tab.r556.full K N tab).Vanishes bad value :=
  r556_ok.vanishes tab_ready (by decide +kernel)

theorem r557_vanishes : (tab.r557.full K N tab).Vanishes bad value :=
  r557_ok.vanishes tab_ready (by decide +kernel)

theorem r558_vanishes : (tab.r558.full K N tab).Vanishes bad value :=
  r558_ok.vanishes tab_ready (by decide +kernel)

theorem r559_vanishes : (tab.r559.full K N tab).Vanishes bad value :=
  r559_ok.vanishes tab_ready (by decide +kernel)

theorem r561_vanishes : (tab.r561.full K N tab).Vanishes bad value :=
  r561_ok.vanishes tab_ready (by decide +kernel)

theorem r562_vanishes : (tab.r562.full K N tab).Vanishes bad value :=
  r562_ok.vanishes tab_ready (by decide +kernel)

theorem r572_vanishes : (tab.r572.full K N tab).Vanishes bad value :=
  r572_ok.vanishes tab_ready (by decide +kernel)

theorem r580_vanishes : (tab.r580.full K N tab).Vanishes bad value :=
  r580_ok.vanishes tab_ready (by decide +kernel)

theorem r581_vanishes : (tab.r581.full K N tab).Vanishes bad value :=
  r581_ok.vanishes tab_ready (by decide +kernel)

theorem r582_vanishes : (tab.r582.full K N tab).Vanishes bad value :=
  r582_ok.vanishes tab_ready (by decide +kernel)

theorem r585_vanishes : (tab.r585.full K N tab).Vanishes bad value :=
  r585_ok.vanishes tab_ready (by decide +kernel)

theorem r586_vanishes : (tab.r586.full K N tab).Vanishes bad value :=
  r586_ok.vanishes tab_ready (by decide +kernel)

theorem r588_vanishes : (tab.r588.full K N tab).Vanishes bad value :=
  r588_ok.vanishes tab_ready (by decide +kernel)

theorem r589_vanishes : (tab.r589.full K N tab).Vanishes bad value :=
  r589_ok.vanishes tab_ready (by decide +kernel)

theorem r590_vanishes : (tab.r590.full K N tab).Vanishes bad value :=
  r590_ok.vanishes tab_ready (by decide +kernel)

theorem r591_vanishes : (tab.r591.full K N tab).Vanishes bad value :=
  r591_ok.vanishes tab_ready (by decide +kernel)

theorem r593_vanishes : (tab.r593.full K N tab).Vanishes bad value :=
  r593_ok.vanishes tab_ready (by decide +kernel)

theorem r594_vanishes : (tab.r594.full K N tab).Vanishes bad value :=
  r594_ok.vanishes tab_ready (by decide +kernel)

theorem r595_vanishes : (tab.r595.full K N tab).Vanishes bad value :=
  r595_ok.vanishes tab_ready (by decide +kernel)

theorem r597_vanishes : (tab.r597.full K N tab).Vanishes bad value :=
  r597_ok.vanishes tab_ready (by decide +kernel)

theorem r598_vanishes : (tab.r598.full K N tab).Vanishes bad value :=
  r598_ok.vanishes tab_ready (by decide +kernel)

theorem r600_vanishes : (tab.r600.full K N tab).Vanishes bad value :=
  r600_ok.vanishes tab_ready (by decide +kernel)

theorem r601_vanishes : (tab.r601.full K N tab).Vanishes bad value :=
  r601_ok.vanishes tab_ready (by decide +kernel)

theorem r602_vanishes : (tab.r602.full K N tab).Vanishes bad value :=
  r602_ok.vanishes tab_ready (by decide +kernel)

theorem r603_vanishes : (tab.r603.full K N tab).Vanishes bad value :=
  r603_ok.vanishes tab_ready (by decide +kernel)

theorem r605_vanishes : (tab.r605.full K N tab).Vanishes bad value :=
  r605_ok.vanishes tab_ready (by decide +kernel)

theorem r606_vanishes : (tab.r606.full K N tab).Vanishes bad value :=
  r606_ok.vanishes tab_ready (by decide +kernel)

theorem r608_vanishes : (tab.r608.full K N tab).Vanishes bad value :=
  r608_ok.vanishes tab_ready (by decide +kernel)

theorem r609_vanishes : (tab.r609.full K N tab).Vanishes bad value :=
  r609_ok.vanishes tab_ready (by decide +kernel)

theorem r611_vanishes : (tab.r611.full K N tab).Vanishes bad value :=
  r611_ok.vanishes tab_ready (by decide +kernel)

theorem r613_vanishes : (tab.r613.full K N tab).Vanishes bad value :=
  r613_ok.vanishes tab_ready (by decide +kernel)

theorem r615_vanishes : (tab.r615.full K N tab).Vanishes bad value :=
  r615_ok.vanishes tab_ready (by decide +kernel)

theorem r616_vanishes : (tab.r616.full K N tab).Vanishes bad value :=
  r616_ok.vanishes tab_ready (by decide +kernel)

theorem r618_vanishes : (tab.r618.full K N tab).Vanishes bad value :=
  r618_ok.vanishes tab_ready (by decide +kernel)

theorem r625_vanishes : (tab.r625.full K N tab).Vanishes bad value :=
  r625_ok.vanishes tab_ready (by decide +kernel)

theorem r626_vanishes : (tab.r626.full K N tab).Vanishes bad value :=
  r626_ok.vanishes tab_ready (by decide +kernel)

theorem r629_vanishes : (tab.r629.full K N tab).Vanishes bad value :=
  r629_ok.vanishes tab_ready (by decide +kernel)

theorem r630_vanishes : (tab.r630.full K N tab).Vanishes bad value :=
  r630_ok.vanishes tab_ready (by decide +kernel)

theorem r631_vanishes : (tab.r631.full K N tab).Vanishes bad value :=
  r631_ok.vanishes tab_ready (by decide +kernel)

theorem r632_vanishes : (tab.r632.full K N tab).Vanishes bad value :=
  r632_ok.vanishes tab_ready (by decide +kernel)

theorem r633_vanishes : (tab.r633.full K N tab).Vanishes bad value :=
  r633_ok.vanishes tab_ready (by decide +kernel)

theorem r635_vanishes : (tab.r635.full K N tab).Vanishes bad value :=
  r635_ok.vanishes tab_ready (by decide +kernel)

theorem r638_vanishes : (tab.r638.full K N tab).Vanishes bad value :=
  r638_ok.vanishes tab_ready (by decide +kernel)

theorem r639_vanishes : (tab.r639.full K N tab).Vanishes bad value :=
  r639_ok.vanishes tab_ready (by decide +kernel)

theorem r648_vanishes : (tab.r648.full K N tab).Vanishes bad value :=
  r648_ok.vanishes tab_ready (by decide +kernel)

theorem r650_vanishes : (tab.r650.full K N tab).Vanishes bad value :=
  r650_ok.vanishes tab_ready (by decide +kernel)

theorem r651_vanishes : (tab.r651.full K N tab).Vanishes bad value :=
  r651_ok.vanishes tab_ready (by decide +kernel)

theorem r655_vanishes : (tab.r655.full K N tab).Vanishes bad value :=
  r655_ok.vanishes tab_ready (by decide +kernel)

theorem r656_vanishes : (tab.r656.full K N tab).Vanishes bad value :=
  r656_ok.vanishes tab_ready (by decide +kernel)

theorem r658_vanishes : (tab.r658.full K N tab).Vanishes bad value :=
  r658_ok.vanishes tab_ready (by decide +kernel)

theorem r659_vanishes : (tab.r659.full K N tab).Vanishes bad value :=
  r659_ok.vanishes tab_ready (by decide +kernel)

theorem r666_vanishes : (tab.r666.full K N tab).Vanishes bad value :=
  r666_ok.vanishes tab_ready (by decide +kernel)

theorem r668_vanishes : (tab.r668.full K N tab).Vanishes bad value :=
  r668_ok.vanishes tab_ready (by decide +kernel)

theorem r669_vanishes : (tab.r669.full K N tab).Vanishes bad value :=
  r669_ok.vanishes tab_ready (by decide +kernel)

theorem r670_vanishes : (tab.r670.full K N tab).Vanishes bad value :=
  r670_ok.vanishes tab_ready (by decide +kernel)

theorem r671_vanishes : (tab.r671.full K N tab).Vanishes bad value :=
  r671_ok.vanishes tab_ready (by decide +kernel)

theorem r672_vanishes : (tab.r672.full K N tab).Vanishes bad value :=
  r672_ok.vanishes tab_ready (by decide +kernel)

theorem r674_vanishes : (tab.r674.full K N tab).Vanishes bad value :=
  r674_ok.vanishes tab_ready (by decide +kernel)

theorem r675_vanishes : (tab.r675.full K N tab).Vanishes bad value :=
  r675_ok.vanishes tab_ready (by decide +kernel)

theorem r676_vanishes : (tab.r676.full K N tab).Vanishes bad value :=
  r676_ok.vanishes tab_ready (by decide +kernel)

theorem r677_vanishes : (tab.r677.full K N tab).Vanishes bad value :=
  r677_ok.vanishes tab_ready (by decide +kernel)

theorem r678_vanishes : (tab.r678.full K N tab).Vanishes bad value :=
  r678_ok.vanishes tab_ready (by decide +kernel)

theorem r679_vanishes : (tab.r679.full K N tab).Vanishes bad value :=
  r679_ok.vanishes tab_ready (by decide +kernel)

theorem r680_vanishes : (tab.r680.full K N tab).Vanishes bad value :=
  r680_ok.vanishes tab_ready (by decide +kernel)

theorem r681_vanishes : (tab.r681.full K N tab).Vanishes bad value :=
  r681_ok.vanishes tab_ready (by decide +kernel)

theorem r683_vanishes : (tab.r683.full K N tab).Vanishes bad value :=
  r683_ok.vanishes tab_ready (by decide +kernel)

theorem r684_vanishes : (tab.r684.full K N tab).Vanishes bad value :=
  r684_ok.vanishes tab_ready (by decide +kernel)

theorem r686_vanishes : (tab.r686.full K N tab).Vanishes bad value :=
  r686_ok.vanishes tab_ready (by decide +kernel)

theorem r687_vanishes : (tab.r687.full K N tab).Vanishes bad value :=
  r687_ok.vanishes tab_ready (by decide +kernel)

theorem r688_vanishes : (tab.r688.full K N tab).Vanishes bad value :=
  r688_ok.vanishes tab_ready (by decide +kernel)

theorem r689_vanishes : (tab.r689.full K N tab).Vanishes bad value :=
  r689_ok.vanishes tab_ready (by decide +kernel)

theorem r690_vanishes : (tab.r690.full K N tab).Vanishes bad value :=
  r690_ok.vanishes tab_ready (by decide +kernel)

theorem r691_vanishes : (tab.r691.full K N tab).Vanishes bad value :=
  r691_ok.vanishes tab_ready (by decide +kernel)

theorem r693_vanishes : (tab.r693.full K N tab).Vanishes bad value :=
  r693_ok.vanishes tab_ready (by decide +kernel)

theorem r695_vanishes : (tab.r695.full K N tab).Vanishes bad value :=
  r695_ok.vanishes tab_ready (by decide +kernel)

theorem r696_vanishes : (tab.r696.full K N tab).Vanishes bad value :=
  r696_ok.vanishes tab_ready (by decide +kernel)

theorem r697_vanishes : (tab.r697.full K N tab).Vanishes bad value :=
  r697_ok.vanishes tab_ready (by decide +kernel)

theorem r698_vanishes : (tab.r698.full K N tab).Vanishes bad value :=
  r698_ok.vanishes tab_ready (by decide +kernel)

theorem r699_vanishes : (tab.r699.full K N tab).Vanishes bad value :=
  r699_ok.vanishes tab_ready (by decide +kernel)

theorem r700_vanishes : (tab.r700.full K N tab).Vanishes bad value :=
  r700_ok.vanishes tab_ready (by decide +kernel)

theorem r701_vanishes : (tab.r701.full K N tab).Vanishes bad value :=
  r701_ok.vanishes tab_ready (by decide +kernel)

theorem r702_vanishes : (tab.r702.full K N tab).Vanishes bad value :=
  r702_ok.vanishes tab_ready (by decide +kernel)

theorem r703_vanishes : (tab.r703.full K N tab).Vanishes bad value :=
  r703_ok.vanishes tab_ready (by decide +kernel)

theorem r704_vanishes : (tab.r704.full K N tab).Vanishes bad value :=
  r704_ok.vanishes tab_ready (by decide +kernel)

theorem r705_vanishes : (tab.r705.full K N tab).Vanishes bad value :=
  r705_ok.vanishes tab_ready (by decide +kernel)

theorem r706_vanishes : (tab.r706.full K N tab).Vanishes bad value :=
  r706_ok.vanishes tab_ready (by decide +kernel)

theorem r707_vanishes : (tab.r707.full K N tab).Vanishes bad value :=
  r707_ok.vanishes tab_ready (by decide +kernel)

theorem r708_vanishes : (tab.r708.full K N tab).Vanishes bad value :=
  r708_ok.vanishes tab_ready (by decide +kernel)

theorem r709_vanishes : (tab.r709.full K N tab).Vanishes bad value :=
  r709_ok.vanishes tab_ready (by decide +kernel)

theorem r710_vanishes : (tab.r710.full K N tab).Vanishes bad value :=
  r710_ok.vanishes tab_ready (by decide +kernel)

theorem r711_vanishes : (tab.r711.full K N tab).Vanishes bad value :=
  r711_ok.vanishes tab_ready (by decide +kernel)

theorem r714_vanishes : (tab.r714.full K N tab).Vanishes bad value :=
  r714_ok.vanishes tab_ready (by decide +kernel)

theorem r715_vanishes : (tab.r715.full K N tab).Vanishes bad value :=
  r715_ok.vanishes tab_ready (by decide +kernel)

theorem r716_vanishes : (tab.r716.full K N tab).Vanishes bad value :=
  r716_ok.vanishes tab_ready (by decide +kernel)

theorem r718_vanishes : (tab.r718.full K N tab).Vanishes bad value :=
  r718_ok.vanishes tab_ready (by decide +kernel)

theorem r719_vanishes : (tab.r719.full K N tab).Vanishes bad value :=
  r719_ok.vanishes tab_ready (by decide +kernel)

theorem r720_vanishes : (tab.r720.full K N tab).Vanishes bad value :=
  r720_ok.vanishes tab_ready (by decide +kernel)

theorem r721_vanishes : (tab.r721.full K N tab).Vanishes bad value :=
  r721_ok.vanishes tab_ready (by decide +kernel)

theorem r722_vanishes : (tab.r722.full K N tab).Vanishes bad value :=
  r722_ok.vanishes tab_ready (by decide +kernel)

theorem r723_vanishes : (tab.r723.full K N tab).Vanishes bad value :=
  r723_ok.vanishes tab_ready (by decide +kernel)

theorem r724_vanishes : (tab.r724.full K N tab).Vanishes bad value :=
  r724_ok.vanishes tab_ready (by decide +kernel)

theorem r725_vanishes : (tab.r725.full K N tab).Vanishes bad value :=
  r725_ok.vanishes tab_ready (by decide +kernel)

theorem r726_vanishes : (tab.r726.full K N tab).Vanishes bad value :=
  r726_ok.vanishes tab_ready (by decide +kernel)

theorem r727_vanishes : (tab.r727.full K N tab).Vanishes bad value :=
  r727_ok.vanishes tab_ready (by decide +kernel)

theorem r728_vanishes : (tab.r728.full K N tab).Vanishes bad value :=
  r728_ok.vanishes tab_ready (by decide +kernel)

theorem r729_vanishes : (tab.r729.full K N tab).Vanishes bad value :=
  r729_ok.vanishes tab_ready (by decide +kernel)

theorem r730_vanishes : (tab.r730.full K N tab).Vanishes bad value :=
  r730_ok.vanishes tab_ready (by decide +kernel)

theorem r731_vanishes : (tab.r731.full K N tab).Vanishes bad value :=
  r731_ok.vanishes tab_ready (by decide +kernel)

theorem r733_vanishes : (tab.r733.full K N tab).Vanishes bad value :=
  r733_ok.vanishes tab_ready (by decide +kernel)

theorem r735_vanishes : (tab.r735.full K N tab).Vanishes bad value :=
  r735_ok.vanishes tab_ready (by decide +kernel)

theorem r738_vanishes : (tab.r738.full K N tab).Vanishes bad value :=
  r738_ok.vanishes tab_ready (by decide +kernel)

theorem r742_vanishes : (tab.r742.full K N tab).Vanishes bad value :=
  r742_ok.vanishes tab_ready (by decide +kernel)

theorem r743_vanishes : (tab.r743.full K N tab).Vanishes bad value :=
  r743_ok.vanishes tab_ready (by decide +kernel)

theorem r744_vanishes : (tab.r744.full K N tab).Vanishes bad value :=
  r744_ok.vanishes tab_ready (by decide +kernel)

theorem r745_vanishes : (tab.r745.full K N tab).Vanishes bad value :=
  r745_ok.vanishes tab_ready (by decide +kernel)

theorem r746_vanishes : (tab.r746.full K N tab).Vanishes bad value :=
  r746_ok.vanishes tab_ready (by decide +kernel)

theorem r747_vanishes : (tab.r747.full K N tab).Vanishes bad value :=
  r747_ok.vanishes tab_ready (by decide +kernel)

theorem r748_vanishes : (tab.r748.full K N tab).Vanishes bad value :=
  r748_ok.vanishes tab_ready (by decide +kernel)

theorem r749_vanishes : (tab.r749.full K N tab).Vanishes bad value :=
  r749_ok.vanishes tab_ready (by decide +kernel)

theorem r750_vanishes : (tab.r750.full K N tab).Vanishes bad value :=
  r750_ok.vanishes tab_ready (by decide +kernel)

theorem r751_vanishes : (tab.r751.full K N tab).Vanishes bad value :=
  r751_ok.vanishes tab_ready (by decide +kernel)

theorem r753_vanishes : (tab.r753.full K N tab).Vanishes bad value :=
  r753_ok.vanishes tab_ready (by decide +kernel)

theorem r754_vanishes : (tab.r754.full K N tab).Vanishes bad value :=
  r754_ok.vanishes tab_ready (by decide +kernel)

theorem r756_vanishes : (tab.r756.full K N tab).Vanishes bad value :=
  r756_ok.vanishes tab_ready (by decide +kernel)

theorem r757_vanishes : (tab.r757.full K N tab).Vanishes bad value :=
  r757_ok.vanishes tab_ready (by decide +kernel)

theorem r758_vanishes : (tab.r758.full K N tab).Vanishes bad value :=
  r758_ok.vanishes tab_ready (by decide +kernel)

theorem r759_vanishes : (tab.r759.full K N tab).Vanishes bad value :=
  r759_ok.vanishes tab_ready (by decide +kernel)

theorem r760_vanishes : (tab.r760.full K N tab).Vanishes bad value :=
  r760_ok.vanishes tab_ready (by decide +kernel)

theorem r761_vanishes : (tab.r761.full K N tab).Vanishes bad value :=
  r761_ok.vanishes tab_ready (by decide +kernel)

theorem r762_vanishes : (tab.r762.full K N tab).Vanishes bad value :=
  r762_ok.vanishes tab_ready (by decide +kernel)

theorem r763_vanishes : (tab.r763.full K N tab).Vanishes bad value :=
  r763_ok.vanishes tab_ready (by decide +kernel)

theorem r764_vanishes : (tab.r764.full K N tab).Vanishes bad value :=
  r764_ok.vanishes tab_ready (by decide +kernel)

theorem r765_vanishes : (tab.r765.full K N tab).Vanishes bad value :=
  r765_ok.vanishes tab_ready (by decide +kernel)

theorem r766_vanishes : (tab.r766.full K N tab).Vanishes bad value :=
  r766_ok.vanishes tab_ready (by decide +kernel)

theorem r767_vanishes : (tab.r767.full K N tab).Vanishes bad value :=
  r767_ok.vanishes tab_ready (by decide +kernel)

theorem r768_vanishes : (tab.r768.full K N tab).Vanishes bad value :=
  r768_ok.vanishes tab_ready (by decide +kernel)

theorem r769_vanishes : (tab.r769.full K N tab).Vanishes bad value :=
  r769_ok.vanishes tab_ready (by decide +kernel)

theorem r770_vanishes : (tab.r770.full K N tab).Vanishes bad value :=
  r770_ok.vanishes tab_ready (by decide +kernel)

theorem r771_vanishes : (tab.r771.full K N tab).Vanishes bad value :=
  r771_ok.vanishes tab_ready (by decide +kernel)

theorem r772_vanishes : (tab.r772.full K N tab).Vanishes bad value :=
  r772_ok.vanishes tab_ready (by decide +kernel)

theorem r773_vanishes : (tab.r773.full K N tab).Vanishes bad value :=
  r773_ok.vanishes tab_ready (by decide +kernel)

theorem r774_vanishes : (tab.r774.full K N tab).Vanishes bad value :=
  r774_ok.vanishes tab_ready (by decide +kernel)

theorem r775_vanishes : (tab.r775.full K N tab).Vanishes bad value :=
  r775_ok.vanishes tab_ready (by decide +kernel)

theorem r776_vanishes : (tab.r776.full K N tab).Vanishes bad value :=
  r776_ok.vanishes tab_ready (by decide +kernel)

theorem r777_vanishes : (tab.r777.full K N tab).Vanishes bad value :=
  r777_ok.vanishes tab_ready (by decide +kernel)

theorem r778_vanishes : (tab.r778.full K N tab).Vanishes bad value :=
  r778_ok.vanishes tab_ready (by decide +kernel)

theorem r779_vanishes : (tab.r779.full K N tab).Vanishes bad value :=
  r779_ok.vanishes tab_ready (by decide +kernel)

theorem r780_vanishes : (tab.r780.full K N tab).Vanishes bad value :=
  r780_ok.vanishes tab_ready (by decide +kernel)

theorem r781_vanishes : (tab.r781.full K N tab).Vanishes bad value :=
  r781_ok.vanishes tab_ready (by decide +kernel)

theorem r788_vanishes : (tab.r788.full K N tab).Vanishes bad value :=
  r788_ok.vanishes tab_ready (by decide +kernel)

theorem r789_vanishes : (tab.r789.full K N tab).Vanishes bad value :=
  r789_ok.vanishes tab_ready (by decide +kernel)

theorem r790_vanishes : (tab.r790.full K N tab).Vanishes bad value :=
  r790_ok.vanishes tab_ready (by decide +kernel)

theorem r791_vanishes : (tab.r791.full K N tab).Vanishes bad value :=
  r791_ok.vanishes tab_ready (by decide +kernel)

theorem r792_vanishes : (tab.r792.full K N tab).Vanishes bad value :=
  r792_ok.vanishes tab_ready (by decide +kernel)

theorem r793_vanishes : (tab.r793.full K N tab).Vanishes bad value :=
  r793_ok.vanishes tab_ready (by decide +kernel)

theorem r794_vanishes : (tab.r794.full K N tab).Vanishes bad value :=
  r794_ok.vanishes tab_ready (by decide +kernel)

theorem r795_vanishes : (tab.r795.full K N tab).Vanishes bad value :=
  r795_ok.vanishes tab_ready (by decide +kernel)

theorem r796_vanishes : (tab.r796.full K N tab).Vanishes bad value :=
  r796_ok.vanishes tab_ready (by decide +kernel)

theorem r797_vanishes : (tab.r797.full K N tab).Vanishes bad value :=
  r797_ok.vanishes tab_ready (by decide +kernel)

theorem r798_vanishes : (tab.r798.full K N tab).Vanishes bad value :=
  r798_ok.vanishes tab_ready (by decide +kernel)

theorem r799_vanishes : (tab.r799.full K N tab).Vanishes bad value :=
  r799_ok.vanishes tab_ready (by decide +kernel)

theorem r800_vanishes : (tab.r800.full K N tab).Vanishes bad value :=
  r800_ok.vanishes tab_ready (by decide +kernel)

theorem r801_vanishes : (tab.r801.full K N tab).Vanishes bad value :=
  r801_ok.vanishes tab_ready (by decide +kernel)

theorem r802_vanishes : (tab.r802.full K N tab).Vanishes bad value :=
  r802_ok.vanishes tab_ready (by decide +kernel)

theorem r803_vanishes : (tab.r803.full K N tab).Vanishes bad value :=
  r803_ok.vanishes tab_ready (by decide +kernel)

theorem r804_vanishes : (tab.r804.full K N tab).Vanishes bad value :=
  r804_ok.vanishes tab_ready (by decide +kernel)

theorem r805_vanishes : (tab.r805.full K N tab).Vanishes bad value :=
  r805_ok.vanishes tab_ready (by decide +kernel)

theorem r806_vanishes : (tab.r806.full K N tab).Vanishes bad value :=
  r806_ok.vanishes tab_ready (by decide +kernel)

theorem r808_vanishes : (tab.r808.full K N tab).Vanishes bad value :=
  r808_ok.vanishes tab_ready (by decide +kernel)

theorem r809_vanishes : (tab.r809.full K N tab).Vanishes bad value :=
  r809_ok.vanishes tab_ready (by decide +kernel)

theorem r810_vanishes : (tab.r810.full K N tab).Vanishes bad value :=
  r810_ok.vanishes tab_ready (by decide +kernel)

theorem r811_vanishes : (tab.r811.full K N tab).Vanishes bad value :=
  r811_ok.vanishes tab_ready (by decide +kernel)

theorem r812_vanishes : (tab.r812.full K N tab).Vanishes bad value :=
  r812_ok.vanishes tab_ready (by decide +kernel)

theorem r813_vanishes : (tab.r813.full K N tab).Vanishes bad value :=
  r813_ok.vanishes tab_ready (by decide +kernel)

theorem r814_vanishes : (tab.r814.full K N tab).Vanishes bad value :=
  r814_ok.vanishes tab_ready (by decide +kernel)

theorem r815_vanishes : (tab.r815.full K N tab).Vanishes bad value :=
  r815_ok.vanishes tab_ready (by decide +kernel)

theorem r816_vanishes : (tab.r816.full K N tab).Vanishes bad value :=
  r816_ok.vanishes tab_ready (by decide +kernel)

theorem r817_vanishes : (tab.r817.full K N tab).Vanishes bad value :=
  r817_ok.vanishes tab_ready (by decide +kernel)

theorem r824_vanishes : (tab.r824.full K N tab).Vanishes bad value :=
  r824_ok.vanishes tab_ready (by decide +kernel)

theorem r826_vanishes : (tab.r826.full K N tab).Vanishes bad value :=
  r826_ok.vanishes tab_ready (by decide +kernel)

theorem r827_vanishes : (tab.r827.full K N tab).Vanishes bad value :=
  r827_ok.vanishes tab_ready (by decide +kernel)

theorem r828_vanishes : (tab.r828.full K N tab).Vanishes bad value :=
  r828_ok.vanishes tab_ready (by decide +kernel)

theorem r829_vanishes : (tab.r829.full K N tab).Vanishes bad value :=
  r829_ok.vanishes tab_ready (by decide +kernel)

theorem r830_vanishes : (tab.r830.full K N tab).Vanishes bad value :=
  r830_ok.vanishes tab_ready (by decide +kernel)

theorem r831_vanishes : (tab.r831.full K N tab).Vanishes bad value :=
  r831_ok.vanishes tab_ready (by decide +kernel)

theorem r832_vanishes : (tab.r832.full K N tab).Vanishes bad value :=
  r832_ok.vanishes tab_ready (by decide +kernel)

theorem r833_vanishes : (tab.r833.full K N tab).Vanishes bad value :=
  r833_ok.vanishes tab_ready (by decide +kernel)

theorem r834_vanishes : (tab.r834.full K N tab).Vanishes bad value :=
  r834_ok.vanishes tab_ready (by decide +kernel)

theorem r838_vanishes : (tab.r838.full K N tab).Vanishes bad value :=
  r838_ok.vanishes tab_ready (by decide +kernel)

theorem r839_vanishes : (tab.r839.full K N tab).Vanishes bad value :=
  r839_ok.vanishes tab_ready (by decide +kernel)

theorem r840_vanishes : (tab.r840.full K N tab).Vanishes bad value :=
  r840_ok.vanishes tab_ready (by decide +kernel)

theorem r841_vanishes : (tab.r841.full K N tab).Vanishes bad value :=
  r841_ok.vanishes tab_ready (by decide +kernel)

theorem r842_vanishes : (tab.r842.full K N tab).Vanishes bad value :=
  r842_ok.vanishes tab_ready (by decide +kernel)

theorem r843_vanishes : (tab.r843.full K N tab).Vanishes bad value :=
  r843_ok.vanishes tab_ready (by decide +kernel)

end QED.FourLoop.LoopB.NumB.System
