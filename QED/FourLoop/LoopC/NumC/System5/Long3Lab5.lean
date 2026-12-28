/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System5.Long3
public import QED.FourLoop.LoopC.NumC.System5.Conv

/-!
# Test of the labels of the certificate huge.x730, part 5
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.System5

theorem x730_l5 : huge.x730.r.LabelPart huge conv.has huge.x730.cuts 5 := by
  decide +kernel

end QED.FourLoop.LoopC.NumC.System5
