/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Basic.Real.Basic

/-!
# The numerical constants of the complex domains

All constants of the continuation domains of the integrand, in one place. The theorems about the
domains use these names and the inequalities between them, not the numbers.
-/

@[expose] public section

namespace QED.FourLoop.SetFourA.Num.Bound

/-- Largest argument of the scale and of the ratio: semiminor axis of their domains. -/
noncomputable def turnBound : ℝ := 151 / 100

/-- Largest modulus of the ratio in its ellipse. -/
noncomputable def ratioBound : ℝ := 147 / 100

/-- Bound for the argument of the long side in the ratio domain. -/
noncomputable def longTurnBound : ℝ := 6 / 5

/-- Bound for the argument of `1 - t` for the two long sides in the ratio domain. -/
noncomputable def longCosineTurn : ℝ := 3 / 5

/-- Factor of the electron denominator in the ratio domain. -/
noncomputable def ratioFactor : ℝ := 1 / 17

/-- Bound for the electron cosines in the ratio domain. -/
noncomputable def ratioCosine : ℝ := 21 / 10

/-- Bound for the angle remainder in the ratio domain. -/
noncomputable def ratioRemainder : ℝ := 5000

/-- Bound for the angle remainder in the scale domain. -/
noncomputable def scaleRemainder : ℝ := 140

/-- Factor of the electron denominator in the core domain. -/
noncomputable def coreFactor : ℝ := 1 / 17

/-- Bound for the electron cosines in the core domain. -/
noncomputable def coreCosine : ℝ := 2

/-- Bound for the angle remainder in the core domain. -/
noncomputable def coreRemainder : ℝ := 10000

/-- Factor of the electron denominator in the angular domain. -/
noncomputable def edgeFactor : ℝ := 1 / 4

/-- Bound for the electron cosines in the angular domain. -/
noncomputable def edgeCosine : ℝ := 6

/-- Bound for the angle remainder in the angular domain. -/
noncomputable def edgeRemainder : ℝ := 20000

end QED.FourLoop.SetFourA.Num.Bound
