/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace QED.ThreeLoop

/-- (Mu₂) The two-loop function `F⁽⁴⁾(u)`, `-1 < u < 0`, of Balzani–Laporta–Passera (2022), eqs.
(21), (22), with `Li₂(z) = ∑_{n ≥ 1} zⁿ/n²` written out. -/
noncomputable def fFour (u : ℝ) : ℝ :=
  (23 * u ^ 6 - 37 * u ^ 5 + 124 * u ^ 4 - 86 * u ^ 3 - 57 * u ^ 2 + 99 * u + 78) /
      (72 * (u - 1) ^ 2 * u * (u + 1)) +
    (12 * u ^ 8 - 11 * u ^ 7 - 78 * u ^ 6 + 21 * u ^ 5 + 4 * u ^ 4 - 15 * u ^ 3 + 13 * u + 6) /
      (12 * (u - 1) ^ 3 * u * (u + 1) ^ 2) * Real.log (-u) +
    (u + 1) * (-u ^ 3 + 7 * u ^ 2 + 8 * u + 6) / (12 * u ^ 2) * Real.log (1 + u) +
    (-7 * u ^ 4 - 8 * u ^ 3 + 8 * u + 7) / (12 * u ^ 2) * Real.log (1 - u) +
    -(3 * u ^ 4 + 5 * u ^ 3 + 7 * u ^ 2 + 5 * u + 3) / (6 * u ^ 2) *
      (4 * ∑' n : ℕ, u ^ (n + 1) / ((n : ℝ) + 1) ^ 2 +
        2 * ∑' n : ℕ, (-u) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 +
        Real.log (-u) * Real.log ((1 - u) ^ 2 * (1 + u)))

end QED.ThreeLoop

end
