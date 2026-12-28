/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.Long62
public import QED.FourLoop.LoopB.NumB.System.AddConv

/-!
# Test of the labels of the certificate add.x269, part 1
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopB.NumB.System

theorem x269_l1 : add.x269.r.LabelPart add add_conv.has add.x269.cuts 1 := by
  decide +kernel

end QED.FourLoop.LoopB.NumB.System
