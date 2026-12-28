/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.Long47
public import QED.FourLoop.LoopB.NumB.System.AddConv

/-!
# Test of the labels of the certificate add.r3578, part 0
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopB.NumB.System

theorem r3578_l0 : add.r3578.r.LabelPart add add_conv.has add.r3578.cuts 0 := by
  decide +kernel

end QED.FourLoop.LoopB.NumB.System
