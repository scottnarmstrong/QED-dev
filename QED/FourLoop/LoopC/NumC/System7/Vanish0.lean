/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System7.Ready
public import QED.FourLoop.LoopC.NumC.System7.Rows0

/-!
# The relations of the certificates at `d = 4`, part 0

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopC.NumC.System7

variable {bad : Finset ℝ}

theorem x777_vanishes :
    (add.x777.full K N add).Vanishes bad value :=
  x777_ok.vanishes add_ready (by decide +kernel)

end QED.FourLoop.LoopC.NumC.System7
