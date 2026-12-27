/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.FourLoop.SetFourA.Num.BoundEdgeFinal
public import QED.FourLoop.SetFourA.Num.BoundStripFinal
public import QED.FourLoop.SetFourA.Num.TailBound

/-!
# All bounds of the integrand

`analyticBounds`: the statement `AnalyticBounds` of the contract for all data whose constants are
not smaller than the proved ones. `boundData` has the proved constants.
-/

@[expose] public section

namespace QED.FourLoop.SetFourA.Num.Bound

/-- The ellipses, the strip and the constants for which the bounds are proved. -/
noncomputable def boundData : BoundData where
  stripWidth := 151 / 100
  stripConst := 6 * 10 ^ 13
  coreEllipse := 9 / 4
  coreConst := 2 * 10 ^ 16
  longWidth := 151 / 100
  longConst := 3 / 2 * 10 ^ 17
  fullEllipse := √(16 / 5)
  panelEllipse := 2
  edgeConst := 10 ^ 19
  lowEnd := 0
  lowRate := 5
  lowConst := 1872365
  highEnd := 0
  highConst := 518096128
  realConst := 277476864

/-- **All bounds of the integrand**, for data with the same ellipses, at most the same widths and at
least the same constants. -/
theorem analyticBounds (c : BoundData) (strip : c.stripWidth ≤ boundData.stripWidth)
    (stripConst : boundData.stripConst ≤ c.stripConst)
    (core : c.coreEllipse = boundData.coreEllipse) (coreConst : boundData.coreConst ≤ c.coreConst)
    (long₀ : 0 < c.longWidth) (long : c.longWidth ≤ boundData.longWidth)
    (longConst : boundData.longConst ≤ c.longConst)
    (full : c.fullEllipse = boundData.fullEllipse) (panel : c.panelEllipse = boundData.panelEllipse)
    (edgeConst : boundData.edgeConst ≤ c.edgeConst) (lowEnd : c.lowEnd ≤ boundData.lowEnd)
    (lowRate : c.lowRate ≤ boundData.lowRate) (lowConst : boundData.lowConst ≤ c.lowConst)
    (highEnd : boundData.highEnd ≤ c.highEnd) (highConst : boundData.highConst ≤ c.highConst)
    (realConst : boundData.realConst ≤ c.realConst) : AnalyticBounds c where
  real := Tail.realBound c realConst
  strip := stripBound c strip stripConst
  core := coreBound c core coreConst
  long := longBound c long₀ long longConst
  edge := edgeBound c full panel edgeConst
  tail := Tail.tailBound c lowEnd lowRate lowConst highEnd highConst

/-- **The bounds with the proved constants.** -/
theorem analyticBounds_boundData : AnalyticBounds boundData :=
  analyticBounds boundData le_rfl le_rfl rfl le_rfl (by norm_num [boundData]) le_rfl le_rfl rfl rfl
    le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl

end QED.FourLoop.SetFourA.Num.Bound
