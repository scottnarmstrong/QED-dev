/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System8.Long2
public import QED.FourLoop.LoopC.NumC.System8.Conv

/-!
# Test of the labels of the certificate wide.d124, part 7
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.System8

theorem d124_l7 : wide.d124.r.LabelPart wide conv.has wide.d124.cuts 7 := by
  decide +kernel

end QED.FourLoop.LoopC.NumC.System8
