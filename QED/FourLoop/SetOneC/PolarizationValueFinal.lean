/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.PolarizationValueLimit
public import QED.FourLoop.SetOneC.PolarizationValueLongitudinal

/-!
# The value of the dressed polarization

The Ward identity for the main electron loop removes the longitudinal part of the inner photon.
With the limit of the nine dressed graphs this proves the value of the dressed polarization.
-/

@[expose] public section

open MeasureTheory

namespace QED.FourLoop.DressedLoop.PolarizationValue

/-- The longitudinal part of the inner photon does not contribute. -/
theorem wardStatement : WardStatement :=
  fun _ hX _ hk μ ν _ he hi => long_zero hX.toRegulated hk ![μ, ν] he hi

/-- The limit of the nine dressed graphs at small energy. -/
theorem dressedLimitStatement : DressedLimitStatement := limit_of_ward wardStatement

/-- One functional represents the two-loop and the dressed polarization. -/
theorem dressedFunctionalStatement : DressedFunctionalStatement :=
  functional_of_low (low_of_limit dressedLimitStatement)

/-- **The value of the dressed polarization.** -/
theorem polarizationValueStatement : PolarizationValueStatement :=
  polarizationValue_of_ward wardStatement

end QED.FourLoop.DressedLoop.PolarizationValue

end
