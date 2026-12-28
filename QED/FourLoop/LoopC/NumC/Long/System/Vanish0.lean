/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Long.System.Ready
public import QED.FourLoop.LoopC.NumC.Long.System.Rows0

/-!
# The relations of the certificates at `d = 4`, part 0

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopC.NumC.Long.System

variable {bad : Finset ℝ}

theorem d210_vanishes :
    (tab.d210.full K N tab).Vanishes bad value :=
  d210_ok.vanishes tab_ready (by decide +kernel)

theorem d211_vanishes :
    (tab.d211.full K N tab).Vanishes bad value :=
  d211_ok.vanishes tab_ready (by decide +kernel)

theorem d212_vanishes :
    (tab.d212.full K N tab).Vanishes bad value :=
  d212_ok.vanishes tab_ready (by decide +kernel)

theorem d213_vanishes :
    (tab.d213.full K N tab).Vanishes bad value :=
  d213_ok.vanishes tab_ready (by decide +kernel)

theorem d214_vanishes :
    (tab.d214.full K N tab).Vanishes bad value :=
  d214_ok.vanishes tab_ready (by decide +kernel)

theorem d215_vanishes :
    (tab.d215.full K N tab).Vanishes bad value :=
  d215_ok.vanishes tab_ready (by decide +kernel)

end QED.FourLoop.LoopC.NumC.Long.System
