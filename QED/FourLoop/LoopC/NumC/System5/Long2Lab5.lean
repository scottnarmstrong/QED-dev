/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System5.Long2
public import QED.FourLoop.LoopC.NumC.System5.Conv

/-!
# Test of the labels of the certificate huge.x729, part 5
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.System5

theorem x729_l5 : huge.x729.r.LabelPart huge conv.has huge.x729.cuts 5 := by
  decide +kernel

end QED.FourLoop.LoopC.NumC.System5
