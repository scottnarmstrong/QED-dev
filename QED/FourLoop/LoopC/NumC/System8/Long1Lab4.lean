/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.System8.Long1
public import QED.FourLoop.LoopC.NumC.System8.Conv

/-!
# Test of the labels of the certificate wide.d93, part 4
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.System8

theorem d93_l4 : wide.d93.r.LabelPart wide conv.has wide.d93.cuts 4 := by
  decide +kernel

end QED.FourLoop.LoopC.NumC.System8
