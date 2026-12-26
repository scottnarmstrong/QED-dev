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

/-- **The coefficient of group I(a)**, one diagram: three second-order vacuum polarizations on the
photon of the one-loop vertex,
`151849/40824 + (32/63) ζ(3) - (2/45) π⁴ = 0.000 876 865 858 889 990 …`.
It is the value of `∫₀¹ (1 - x) Π̂⁽²⁾(x²/(1 - x))³ dx` (`a1EightSetIa_eq_integral`). -/
noncomputable def a1EightSetIa : ℝ :=
  151849 / 40824 + 32 / 63 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 - 2 / 45 * Real.pi ^ 4

end QED.FourLoop

end
