/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System5.Long0

/-!
# Tests of the rows of the certificate huge.x727, parts 6 and 7
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.System5

theorem x727_r6 : huge.x727.r.RowPart huge huge.x727.cuts 6 := by
  decide +kernel

theorem x727_r7 : huge.x727.r.RowPart huge huge.x727.cuts 7 := by
  decide +kernel

end QED.FourLoop.LoopC.NumC.System5
