/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.Long64

/-!
# Tests of the rows of the certificate add.x293, parts 0 and 1
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopB.NumB.System

theorem x293_r0 : add.x293.r.RowPart add add.x293.cuts 0 := by
  decide +kernel

theorem x293_r1 : add.x293.r.RowPart add add.x293.cuts 1 := by
  decide +kernel

end QED.FourLoop.LoopB.NumB.System
