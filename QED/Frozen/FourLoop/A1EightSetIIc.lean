/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace QED.FourLoop

/-- **The coefficient of group II(c)**, 12 diagrams: two second-order vacuum polarizations on the
same photon of the two-loop vertex without closed loop. With `ζ(k) = ∑_{n ≥ 1} n⁻ᵏ`:
`-3067/6480 - (151/405) π² + (1459/270) ζ(3) - (385/36) ζ(5) - (139/864) π⁴ - (77/54) π² ζ(3)
  + (11/18) π⁴ ln 2 = -0.073 452 153 518 888 …`. -/
noncomputable def a1EightSetIIc : ℝ :=
  -3067 / 6480 - 151 / 405 * Real.pi ^ 2 + 1459 / 270 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 -
    385 / 36 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5 - 139 / 864 * Real.pi ^ 4 -
    77 / 54 * Real.pi ^ 2 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 +
    11 / 18 * Real.pi ^ 4 * Real.log 2

end QED.FourLoop

end
