/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System5.Long4
public import QED.FourLoop.LoopC.NumC.System5.Conv

/-!
# Test of the labels of the certificate huge.x731, part 6
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.System5

theorem x731_l6 : huge.x731.r.LabelPart huge conv.has huge.x731.cuts 6 := by
  decide +kernel

end QED.FourLoop.LoopC.NumC.System5
