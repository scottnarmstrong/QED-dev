/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.SystemBounds

/-!
# The coefficients of the system for the limits, set 3: the slopes 172 to 263

The theorems are checked one after the other, so that the memory of one is free for the next.
-/

@[expose] public section

open QED.FourLoop.GroupV.Path

set_option Elab.async false

namespace QED.FourLoop.GroupV.SetThree.Path.System

/-- The test of the coefficients for the slopes 172 to 184. -/
theorem coefficients21 : checkSlopes 438 358 207 7 20873541058560000 9 172 13 RowFactors.factors 20
    denominator lead columnEntries limitRow coefficientRow = true := by
  decide +kernel

/-- The test of the coefficients for the slopes 185 to 201. -/
theorem coefficients22 : checkSlopes 438 358 207 7 20873541058560000 9 185 17 RowFactors.factors 20
    denominator lead columnEntries limitRow coefficientRow = true := by
  decide +kernel

/-- The test of the coefficients for the slopes 202 to 227. -/
theorem coefficients23 : checkSlopes 438 358 207 7 20873541058560000 9 202 26 RowFactors.factors 20
    denominator lead columnEntries limitRow coefficientRow = true := by
  decide +kernel

/-- The test of the coefficients for the slopes 228 to 263. -/
theorem coefficients24 : checkSlopes 438 358 207 7 20873541058560000 9 228 36 RowFactors.factors 20
    denominator lead columnEntries limitRow coefficientRow = true := by
  decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.System

end
