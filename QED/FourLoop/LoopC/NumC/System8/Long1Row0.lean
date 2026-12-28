/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System8.Long1

/-!
# Tests of the rows of the certificate wide.d93, parts 0 and 1
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.System8

theorem d93_r0 : wide.d93.r.RowPart wide wide.d93.cuts 0 := by
  decide +kernel

theorem d93_r1 : wide.d93.r.RowPart wide wide.d93.cuts 1 := by
  decide +kernel

end QED.FourLoop.LoopC.NumC.System8
