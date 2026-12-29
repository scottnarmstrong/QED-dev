/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.SystemBounds

/-!
# The coefficients of the system for the limits, set 3: the slopes 50 to 72

The theorems are checked one after the other, so that the memory of one is free for the next.
-/

@[expose] public section

open QED.FourLoop.GroupV.Path

set_option Elab.async false

namespace QED.FourLoop.GroupV.SetThree.Path.System

/-- The test of the coefficients for the slopes 50 to 54. -/
theorem coefficients9 : checkSlopes 438 358 207 7 20873541058560000 9 50 5 RowFactors.factors 20
    denominator lead columnEntries limitRow coefficientRow = true := by
  decide +kernel

/-- The test of the coefficients for the slopes 55 to 60. -/
theorem coefficients10 : checkSlopes 438 358 207 7 20873541058560000 9 55 6 RowFactors.factors 20
    denominator lead columnEntries limitRow coefficientRow = true := by
  decide +kernel

/-- The test of the coefficients for the slopes 61 to 65. -/
theorem coefficients11 : checkSlopes 438 358 207 7 20873541058560000 9 61 5 RowFactors.factors 20
    denominator lead columnEntries limitRow coefficientRow = true := by
  decide +kernel

/-- The test of the coefficients for the slopes 66 to 72. -/
theorem coefficients12 : checkSlopes 438 358 207 7 20873541058560000 9 66 7 RowFactors.factors 20
    denominator lead columnEntries limitRow coefficientRow = true := by
  decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.System

end
