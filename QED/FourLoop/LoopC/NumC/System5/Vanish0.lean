/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System5.Ready
public import QED.FourLoop.LoopC.NumC.System5.Cert0
public import QED.FourLoop.LoopC.NumC.System5.Cert1
public import QED.FourLoop.LoopC.NumC.System5.Cert2
public import QED.FourLoop.LoopC.NumC.System5.Cert3
public import QED.FourLoop.LoopC.NumC.System5.Cert4

/-!
# The relations of the certificates at `d = 4`, part 0

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopC.NumC.System5

variable {bad : Finset ℝ}

theorem x727_vanishes :
    (huge.x727.full K N huge).Vanishes bad value :=
  x727_ok.vanishes huge_ready (by decide +kernel)

theorem x728_vanishes :
    (huge.x728.full K N huge).Vanishes bad value :=
  x728_ok.vanishes huge_ready (by decide +kernel)

theorem x729_vanishes :
    (huge.x729.full K N huge).Vanishes bad value :=
  x729_ok.vanishes huge_ready (by decide +kernel)

theorem x730_vanishes :
    (huge.x730.full K N huge).Vanishes bad value :=
  x730_ok.vanishes huge_ready (by decide +kernel)

theorem x731_vanishes :
    (huge.x731.full K N huge).Vanishes bad value :=
  x731_ok.vanishes huge_ready (by decide +kernel)

end QED.FourLoop.LoopC.NumC.System5
