/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.NumPanelEnd

/-!
# Group I(c), decimals: the last panel against the regular panels

The approximate solutions on `[31 / 32, 63 / 64]` and on `[63 / 64, 1)` at their common end point,
with the error collected on the regular panels.
-/

@[expose] public section

namespace QED.FourLoop.DressedLoop.Num.PanelEnd

/-- **The passage at `x = 63 / 64`.** -/
theorem joins : data.Joins := by
  unfold Digits.LastData.Joins
  decide +kernel

/-- **The value of the coefficient from the data**, with all errors of the last panel. -/
theorem value_bound : |data.value -
    111309139875173888309565009205701481234460640064101 / 10 ^ 52| +
      data.valueErr ≤ 1 / 10 ^ 51 := by decide +kernel

end QED.FourLoop.DressedLoop.Num.PanelEnd

end
