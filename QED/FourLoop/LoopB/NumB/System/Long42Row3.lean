/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.Long42

/-!
# Tests of the rows of the certificate wide.x249, parts 6 and 7
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopB.NumB.System

theorem x249_r6 : wide.x249.r.RowPart wide wide.x249.cuts 6 := by
  decide +kernel

theorem x249_r7 : wide.x249.r.RowPart wide wide.x249.cuts 7 := by
  decide +kernel

end QED.FourLoop.LoopB.NumB.System
