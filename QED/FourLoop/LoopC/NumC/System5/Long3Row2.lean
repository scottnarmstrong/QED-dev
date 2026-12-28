/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System5.Long3

/-!
# Tests of the rows of the certificate huge.x730, parts 4 and 5
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.System5

theorem x730_r4 : huge.x730.r.RowPart huge huge.x730.cuts 4 := by
  decide +kernel

theorem x730_r5 : huge.x730.r.RowPart huge huge.x730.cuts 5 := by
  decide +kernel

end QED.FourLoop.LoopC.NumC.System5
