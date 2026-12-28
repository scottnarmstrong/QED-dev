/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System4.Long2
public import QED.FourLoop.LoopC.NumC.System4.Conv

/-!
# Test of the labels of the certificate big.x721, part 2
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.System4

theorem x721_l2 : big.x721.r.LabelPart big conv.has big.x721.cuts 2 := by
  decide +kernel

end QED.FourLoop.LoopC.NumC.System4
