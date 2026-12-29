/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.SystemBounds

/-!
# The coefficients of the system for the limits, set 3: the slopes 0 to 25

The theorems are checked one after the other, so that the memory of one is free for the next.
-/

@[expose] public section

open QED.FourLoop.GroupV.Path

set_option Elab.async false

namespace QED.FourLoop.GroupV.SetThree.Path.System

/-- The test of the coefficients for the slopes 0 to 3. -/
theorem coefficients1 : checkSlopes 438 358 207 7 20873541058560000 9 0 4 RowFactors.factors 20
    denominator lead columnEntries limitRow coefficientRow = true := by
  decide +kernel

/-- The test of the coefficients for the slopes 4 to 7. -/
theorem coefficients2 : checkSlopes 438 358 207 7 20873541058560000 9 4 4 RowFactors.factors 20
    denominator lead columnEntries limitRow coefficientRow = true := by
  decide +kernel

/-- The test of the coefficients for the slopes 8 to 15. -/
theorem coefficients3 : checkSlopes 438 358 207 7 20873541058560000 9 8 8 RowFactors.factors 20
    denominator lead columnEntries limitRow coefficientRow = true := by
  decide +kernel

/-- The test of the coefficients for the slopes 16 to 25. -/
theorem coefficients4 : checkSlopes 438 358 207 7 20873541058560000 9 16 10 RowFactors.factors 20
    denominator lead columnEntries limitRow coefficientRow = true := by
  decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.System

end
