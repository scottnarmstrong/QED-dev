/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System5.Long0
public import QED.FourLoop.LoopC.NumC.System5.Conv

/-!
# Test of the labels of the certificate huge.x727, part 0
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.System5

theorem x727_l0 : huge.x727.r.LabelPart huge conv.has huge.x727.cuts 0 := by
  decide +kernel

end QED.FourLoop.LoopC.NumC.System5
