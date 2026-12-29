/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.SystemBounds

/-!
# The coefficients of the system for the limits, set 3: the slopes 120 to 171

The theorems are checked one after the other, so that the memory of one is free for the next.
-/

@[expose] public section

open QED.FourLoop.GroupV.Path

set_option Elab.async false

namespace QED.FourLoop.GroupV.SetThree.Path.System

/-- The test of the coefficients for the slopes 120 to 136. -/
theorem coefficients17 : checkSlopes 438 358 207 7 20873541058560000 9 120 17 RowFactors.factors 20
    denominator lead columnEntries limitRow coefficientRow = true := by
  decide +kernel

/-- The test of the coefficients for the slopes 137 to 148. -/
theorem coefficients18 : checkSlopes 438 358 207 7 20873541058560000 9 137 12 RowFactors.factors 20
    denominator lead columnEntries limitRow coefficientRow = true := by
  decide +kernel

/-- The test of the coefficients for the slopes 149 to 161. -/
theorem coefficients19 : checkSlopes 438 358 207 7 20873541058560000 9 149 13 RowFactors.factors 20
    denominator lead columnEntries limitRow coefficientRow = true := by
  decide +kernel

/-- The test of the coefficients for the slopes 162 to 171. -/
theorem coefficients20 : checkSlopes 438 358 207 7 20873541058560000 9 162 10 RowFactors.factors 20
    denominator lead columnEntries limitRow coefficientRow = true := by
  decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.System

end
