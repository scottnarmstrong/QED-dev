/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System5.Long1
public import QED.FourLoop.LoopC.NumC.System5.Conv

/-!
# Test of the labels of the certificate huge.x728, part 1
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.System5

theorem x728_l1 : huge.x728.r.LabelPart huge conv.has huge.x728.cuts 1 := by
  decide +kernel

end QED.FourLoop.LoopC.NumC.System5
