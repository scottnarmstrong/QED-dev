/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.SystemBounds

/-!
# The coefficients of the system for the limits, set 3: the slopes 26 to 49

The theorems are checked one after the other, so that the memory of one is free for the next.
-/

@[expose] public section

open QED.FourLoop.GroupV.Path

set_option Elab.async false

namespace QED.FourLoop.GroupV.SetThree.Path.System

/-- The test of the coefficients for the slopes 26 to 32. -/
theorem coefficients5 : checkSlopes 438 358 207 7 20873541058560000 9 26 7 RowFactors.factors 20
    denominator lead columnEntries limitRow coefficientRow = true := by
  decide +kernel

/-- The test of the coefficients for the slopes 33 to 37. -/
theorem coefficients6 : checkSlopes 438 358 207 7 20873541058560000 9 33 5 RowFactors.factors 20
    denominator lead columnEntries limitRow coefficientRow = true := by
  decide +kernel

/-- The test of the coefficients for the slopes 38 to 44. -/
theorem coefficients7 : checkSlopes 438 358 207 7 20873541058560000 9 38 7 RowFactors.factors 20
    denominator lead columnEntries limitRow coefficientRow = true := by
  decide +kernel

/-- The test of the coefficients for the slopes 45 to 49. -/
theorem coefficients8 : checkSlopes 438 358 207 7 20873541058560000 9 45 5 RowFactors.factors 20
    denominator lead columnEntries limitRow coefficientRow = true := by
  decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.System

end
