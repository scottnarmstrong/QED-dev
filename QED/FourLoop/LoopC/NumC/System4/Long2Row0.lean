/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System4.Long2

/-!
# Tests of the rows of the certificate big.x721, parts 0 and 1
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.System4

theorem x721_r0 : big.x721.r.RowPart big big.x721.cuts 0 := by
  decide +kernel

theorem x721_r1 : big.x721.r.RowPart big big.x721.cuts 1 := by
  decide +kernel

end QED.FourLoop.LoopC.NumC.System4
