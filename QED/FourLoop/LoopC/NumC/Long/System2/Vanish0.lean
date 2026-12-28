/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Long.System2.Ready
public import QED.FourLoop.LoopC.NumC.Long.System2.Rows0

/-!
# The relations of the certificates at `d = 4`, part 0

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopC.NumC.Long.System2

variable {bad : Finset ℝ}

theorem d93_vanishes :
    (tab.d93.full K N tab).Vanishes bad value :=
  d93_ok.vanishes tab_ready (by decide +kernel)

theorem d216_vanishes :
    (tab.d216.full K N tab).Vanishes bad value :=
  d216_ok.vanishes tab_ready (by decide +kernel)

theorem d217_vanishes :
    (tab.d217.full K N tab).Vanishes bad value :=
  d217_ok.vanishes tab_ready (by decide +kernel)

theorem d218_vanishes :
    (tab.d218.full K N tab).Vanishes bad value :=
  d218_ok.vanishes tab_ready (by decide +kernel)

theorem d219_vanishes :
    (tab.d219.full K N tab).Vanishes bad value :=
  d219_ok.vanishes tab_ready (by decide +kernel)

theorem d220_vanishes :
    (tab.d220.full K N tab).Vanishes bad value :=
  d220_ok.vanishes tab_ready (by decide +kernel)

theorem d221_vanishes :
    (tab.d221.full K N tab).Vanishes bad value :=
  d221_ok.vanishes tab_ready (by decide +kernel)

theorem d222_vanishes :
    (tab.d222.full K N tab).Vanishes bad value :=
  d222_ok.vanishes tab_ready (by decide +kernel)

end QED.FourLoop.LoopC.NumC.Long.System2
