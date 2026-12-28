/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.Long64
public import QED.FourLoop.LoopB.NumB.System.AddConv

/-!
# Test of the labels of the certificate add.x293, part 5
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopB.NumB.System

theorem x293_l5 : add.x293.r.LabelPart add add_conv.has add.x293.cuts 5 := by
  decide +kernel

end QED.FourLoop.LoopB.NumB.System
