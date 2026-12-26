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

/-- **The coefficient of group I(b)**, 6 diagrams: one second-order and one fourth-order vacuum
polarization on the photon of the one-loop vertex. With `ζ(k) = ∑_{n ≥ 1} n⁻ᵏ` and
`a₄ = ∑_{n ≥ 1} 2⁻ⁿ n⁻⁴`:
`-36653/3600 + (470/243) π² - (1561/1350) ζ(3) - (175/18) ζ(5) - (7/6075) π⁴ - (1664/135) a₄
  + (208/405) π² ln² 2 - (70/27) π² ζ(3) - (208/405) ln⁴ 2 + (5/9) π⁴ ln 2
  = 0.015 325 282 902 01 …`.
It is the value of `∫₀¹ 2 (1 - x) Π̂⁽²⁾(s) Π̂⁽⁴⁾(s) dx` with `s = x²/(1 - x)`
(`a1EightSetIb_eq_integral`). -/
noncomputable def a1EightSetIb : ℝ :=
  -36653 / 3600 + 470 / 243 * Real.pi ^ 2 - 1561 / 1350 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 -
    175 / 18 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5 - 7 / 6075 * Real.pi ^ 4 -
    1664 / 135 * ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 4 +
    208 / 405 * Real.pi ^ 2 * Real.log 2 ^ 2 -
    70 / 27 * Real.pi ^ 2 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 - 208 / 405 * Real.log 2 ^ 4 +
    5 / 9 * Real.pi ^ 4 * Real.log 2

end QED.FourLoop

end
