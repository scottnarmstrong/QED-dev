/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System8.Ready
public import QED.FourLoop.LoopC.NumC.System8.Heads
public import QED.FourLoop.LoopC.NumC.System8.Cert1
public import QED.FourLoop.LoopC.NumC.System8.Cert2
public import QED.FourLoop.LoopC.NumC.System8.Rows0
public import QED.FourLoop.LoopC.NumC.System8.Rows3

/-!
# The relations of the certificates at `d = 4`, part 0

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopC.NumC.System8

variable {bad : Finset ℝ}

theorem d91_vanishes :
    (tab.d91.full K N tab).Vanishes bad value :=
  d91_ok.vanishes tab_ready (by decide +kernel)

theorem d97_vanishes :
    (tab.d97.full K N tab).Vanishes bad value :=
  d97_ok.vanishes tab_ready (by decide +kernel)

theorem d105_vanishes :
    (tab.d105.full K N tab).Vanishes bad value :=
  d105_ok.vanishes tab_ready (by decide +kernel)

theorem d184_vanishes :
    (tab.d184.full K N tab).Vanishes bad value :=
  d184_ok.vanishes tab_ready (by decide +kernel)

theorem r85_vanishes :
    (tab.r85.full K N tab).Vanishes bad value :=
  r85_ok.vanishes tab_ready (by decide +kernel)

theorem r155_vanishes :
    (tab.r155.full K N tab).Vanishes bad value :=
  r155_ok.vanishes tab_ready (by decide +kernel)

theorem r1213_vanishes :
    (tab.r1213.full K N tab).Vanishes bad value :=
  r1213_ok.vanishes tab_ready (by decide +kernel)

theorem r1658_vanishes :
    (tab.r1658.full K N tab).Vanishes bad value :=
  r1658_ok.vanishes tab_ready (by decide +kernel)

theorem r1679_vanishes :
    (tab.r1679.full K N tab).Vanishes bad value :=
  r1679_ok.vanishes tab_ready (by decide +kernel)

theorem r1782_vanishes :
    (tab.r1782.full K N tab).Vanishes bad value :=
  r1782_ok.vanishes tab_ready (by decide +kernel)

theorem r1784_vanishes :
    (tab.r1784.full K N tab).Vanishes bad value :=
  r1784_ok.vanishes tab_ready (by decide +kernel)

theorem r1785_vanishes :
    (tab.r1785.full K N tab).Vanishes bad value :=
  r1785_ok.vanishes tab_ready (by decide +kernel)

theorem r3187_vanishes :
    (tab.r3187.full K N tab).Vanishes bad value :=
  r3187_ok.vanishes tab_ready (by decide +kernel)

theorem r3260_vanishes :
    (tab.r3260.full K N tab).Vanishes bad value :=
  r3260_ok.vanishes tab_ready (by decide +kernel)

theorem r3335_vanishes :
    (tab.r3335.full K N tab).Vanishes bad value :=
  r3335_ok.vanishes tab_ready (by decide +kernel)

theorem r3336_vanishes :
    (tab.r3336.full K N tab).Vanishes bad value :=
  r3336_ok.vanishes tab_ready (by decide +kernel)

theorem r3367_vanishes :
    (tab.r3367.full K N tab).Vanishes bad value :=
  r3367_ok.vanishes tab_ready (by decide +kernel)

theorem r3482_vanishes :
    (tab.r3482.full K N tab).Vanishes bad value :=
  r3482_ok.vanishes tab_ready (by decide +kernel)

theorem r3563_vanishes :
    (tab.r3563.full K N tab).Vanishes bad value :=
  r3563_ok.vanishes tab_ready (by decide +kernel)

theorem r3742_vanishes :
    (tab.r3742.full K N tab).Vanishes bad value :=
  r3742_ok.vanishes tab_ready (by decide +kernel)

theorem r3780_vanishes :
    (tab.r3780.full K N tab).Vanishes bad value :=
  r3780_ok.vanishes tab_ready (by decide +kernel)

theorem r3801_vanishes :
    (tab.r3801.full K N tab).Vanishes bad value :=
  r3801_ok.vanishes tab_ready (by decide +kernel)

theorem r4444_vanishes :
    (tab.r4444.full K N tab).Vanishes bad value :=
  r4444_ok.vanishes tab_ready (by decide +kernel)

theorem r4589_vanishes :
    (tab.r4589.full K N tab).Vanishes bad value :=
  r4589_ok.vanishes tab_ready (by decide +kernel)

theorem r4594_vanishes :
    (tab.r4594.full K N tab).Vanishes bad value :=
  r4594_ok.vanishes tab_ready (by decide +kernel)

theorem r4651_vanishes :
    (tab.r4651.full K N tab).Vanishes bad value :=
  r4651_ok.vanishes tab_ready (by decide +kernel)

theorem r4682_vanishes :
    (tab.r4682.full K N tab).Vanishes bad value :=
  r4682_ok.vanishes tab_ready (by decide +kernel)

theorem r4683_vanishes :
    (tab.r4683.full K N tab).Vanishes bad value :=
  r4683_ok.vanishes tab_ready (by decide +kernel)

theorem r4684_vanishes :
    (tab.r4684.full K N tab).Vanishes bad value :=
  r4684_ok.vanishes tab_ready (by decide +kernel)

theorem r4685_vanishes :
    (tab.r4685.full K N tab).Vanishes bad value :=
  r4685_ok.vanishes tab_ready (by decide +kernel)

theorem r4691_vanishes :
    (tab.r4691.full K N tab).Vanishes bad value :=
  r4691_ok.vanishes tab_ready (by decide +kernel)

theorem r4692_vanishes :
    (tab.r4692.full K N tab).Vanishes bad value :=
  r4692_ok.vanishes tab_ready (by decide +kernel)

theorem r4693_vanishes :
    (tab.r4693.full K N tab).Vanishes bad value :=
  r4693_ok.vanishes tab_ready (by decide +kernel)

theorem r4699_vanishes :
    (tab.r4699.full K N tab).Vanishes bad value :=
  r4699_ok.vanishes tab_ready (by decide +kernel)

theorem r4700_vanishes :
    (tab.r4700.full K N tab).Vanishes bad value :=
  r4700_ok.vanishes tab_ready (by decide +kernel)

theorem r4705_vanishes :
    (tab.r4705.full K N tab).Vanishes bad value :=
  r4705_ok.vanishes tab_ready (by decide +kernel)

theorem r4707_vanishes :
    (tab.r4707.full K N tab).Vanishes bad value :=
  r4707_ok.vanishes tab_ready (by decide +kernel)

theorem r4710_vanishes :
    (tab.r4710.full K N tab).Vanishes bad value :=
  r4710_ok.vanishes tab_ready (by decide +kernel)

theorem r4714_vanishes :
    (tab.r4714.full K N tab).Vanishes bad value :=
  r4714_ok.vanishes tab_ready (by decide +kernel)

theorem r4715_vanishes :
    (tab.r4715.full K N tab).Vanishes bad value :=
  r4715_ok.vanishes tab_ready (by decide +kernel)

theorem x778_vanishes :
    (tab.x778.full K N tab).Vanishes bad value :=
  x778_ok.vanishes tab_ready (by decide +kernel)

theorem x779_vanishes :
    (tab.x779.full K N tab).Vanishes bad value :=
  x779_ok.vanishes tab_ready (by decide +kernel)

theorem x780_vanishes :
    (tab.x780.full K N tab).Vanishes bad value :=
  x780_ok.vanishes tab_ready (by decide +kernel)

theorem x781_vanishes :
    (tab.x781.full K N tab).Vanishes bad value :=
  x781_ok.vanishes tab_ready (by decide +kernel)

theorem x782_vanishes :
    (tab.x782.full K N tab).Vanishes bad value :=
  x782_ok.vanishes tab_ready (by decide +kernel)

theorem x783_vanishes :
    (tab.x783.full K N tab).Vanishes bad value :=
  x783_ok.vanishes tab_ready (by decide +kernel)

theorem x784_vanishes :
    (tab.x784.full K N tab).Vanishes bad value :=
  x784_ok.vanishes tab_ready (by decide +kernel)

theorem x785_vanishes :
    (tab.x785.full K N tab).Vanishes bad value :=
  x785_ok.vanishes tab_ready (by decide +kernel)

theorem x786_vanishes :
    (tab.x786.full K N tab).Vanishes bad value :=
  x786_ok.vanishes tab_ready (by decide +kernel)

theorem x787_vanishes :
    (tab.x787.full K N tab).Vanishes bad value :=
  x787_ok.vanishes tab_ready (by decide +kernel)

theorem x788_vanishes :
    (tab.x788.full K N tab).Vanishes bad value :=
  x788_ok.vanishes tab_ready (by decide +kernel)

theorem x789_vanishes :
    (tab.x789.full K N tab).Vanishes bad value :=
  x789_ok.vanishes tab_ready (by decide +kernel)

theorem x791_vanishes :
    (tab.x791.full K N tab).Vanishes bad value :=
  x791_ok.vanishes tab_ready (by decide +kernel)

theorem x792_vanishes :
    (tab.x792.full K N tab).Vanishes bad value :=
  x792_ok.vanishes tab_ready (by decide +kernel)

theorem x793_vanishes :
    (tab.x793.full K N tab).Vanishes bad value :=
  x793_ok.vanishes tab_ready (by decide +kernel)

theorem x794_vanishes :
    (tab.x794.full K N tab).Vanishes bad value :=
  x794_ok.vanishes tab_ready (by decide +kernel)

theorem x795_vanishes :
    (tab.x795.full K N tab).Vanishes bad value :=
  x795_ok.vanishes tab_ready (by decide +kernel)

theorem x796_vanishes :
    (tab.x796.full K N tab).Vanishes bad value :=
  x796_ok.vanishes tab_ready (by decide +kernel)

theorem x797_vanishes :
    (tab.x797.full K N tab).Vanishes bad value :=
  x797_ok.vanishes tab_ready (by decide +kernel)

theorem x798_vanishes :
    (tab.x798.full K N tab).Vanishes bad value :=
  x798_ok.vanishes tab_ready (by decide +kernel)

theorem x799_vanishes :
    (tab.x799.full K N tab).Vanishes bad value :=
  x799_ok.vanishes tab_ready (by decide +kernel)

theorem d93_vanishes (hh : headsBad heads ⊆ bad) :
    (wide.d93.full K N wide).Vanishes bad value :=
  d93_ok.vanishes_off wide_ready (by decide +kernel)
    ((headBad_subset (q := (wide, wide.d93)) (List.mem_of_getElem? (i := 0) rfl)).trans hh)

theorem d124_vanishes (hh : headsBad heads ⊆ bad) :
    (wide.d124.full K N wide).Vanishes bad value :=
  d124_ok.vanishes_off wide_ready (by decide +kernel)
    ((headBad_subset (q := (wide, wide.d124)) (List.mem_of_getElem? (i := 1) rfl)).trans hh)

theorem r4708_vanishes :
    (add.r4708.full K N add).Vanishes bad value :=
  r4708_ok.vanishes add_ready (by decide +kernel)

theorem r4709_vanishes :
    (add.r4709.full K N add).Vanishes bad value :=
  r4709_ok.vanishes add_ready (by decide +kernel)

theorem x790_vanishes :
    (add.x790.full K N add).Vanishes bad value :=
  x790_ok.vanishes add_ready (by decide +kernel)

end QED.FourLoop.LoopC.NumC.System8
