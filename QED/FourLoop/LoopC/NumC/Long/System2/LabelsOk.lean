/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Long.System2.Ends
public import QED.FourLoop.LoopB.LabelSystemNums

/-!
# The labels of the functions and of their derivatives are accepted
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.Long.System2

/-- The labels of all functions and of the derivatives are accepted. -/
theorem labels_ok : allFrom (labelOk N label) 0 (firstNull K N) = true := by
  decide +kernel

end QED.FourLoop.LoopC.NumC.Long.System2
