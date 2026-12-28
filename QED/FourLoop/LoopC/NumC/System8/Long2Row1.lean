/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System8.Long2

/-!
# Tests of the rows of the certificate wide.d124, parts 2 and 3
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.System8

theorem d124_r2 : wide.d124.r.RowPart wide wide.d124.cuts 2 := by
  decide +kernel

theorem d124_r3 : wide.d124.r.RowPart wide wide.d124.cuts 3 := by
  decide +kernel

end QED.FourLoop.LoopC.NumC.System8
