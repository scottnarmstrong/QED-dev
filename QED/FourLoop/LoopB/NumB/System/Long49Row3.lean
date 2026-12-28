/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.Long49

/-!
# Tests of the rows of the certificate add.x230, parts 6 and 7
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopB.NumB.System

theorem x230_r6 : add.x230.r.RowPart add add.x230.cuts 6 := by
  decide +kernel

theorem x230_r7 : add.x230.r.RowPart add add.x230.cuts 7 := by
  decide +kernel

end QED.FourLoop.LoopB.NumB.System
