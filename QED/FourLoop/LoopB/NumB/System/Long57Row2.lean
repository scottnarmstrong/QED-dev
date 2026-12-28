/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.Long57

/-!
# Tests of the rows of the certificate add.r180, parts 4 and 5
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopB.NumB.System

theorem r180_r4 : add.r180.r.RowPart add add.r180.cuts 4 := by
  decide +kernel

theorem r180_r5 : add.r180.r.RowPart add add.r180.cuts 5 := by
  decide +kernel

end QED.FourLoop.LoopB.NumB.System
