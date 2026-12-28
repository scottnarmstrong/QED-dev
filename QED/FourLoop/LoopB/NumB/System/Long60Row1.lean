/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.Long60

/-!
# Tests of the rows of the certificate add.r1418, parts 2 and 3
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopB.NumB.System

theorem r1418_r2 : add.r1418.r.RowPart add add.r1418.cuts 2 := by
  decide +kernel

theorem r1418_r3 : add.r1418.r.RowPart add add.r1418.cuts 3 := by
  decide +kernel

end QED.FourLoop.LoopB.NumB.System
