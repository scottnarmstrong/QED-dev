/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.Long57

/-!
# Tests of the rows of the certificate add.r180, parts 2 and 3
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopB.NumB.System

theorem r180_r2 : add.r180.r.RowPart add add.r180.cuts 2 := by
  decide +kernel

theorem r180_r3 : add.r180.r.RowPart add add.r180.cuts 3 := by
  decide +kernel

end QED.FourLoop.LoopB.NumB.System
