/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.ParamHPL
public import QED.Polylog.Basic

/-!
# The fiber function of the derivative of the dotted I7

At fixed `b` the remaining variables of the derivative integral give a combination of harmonic
polylogarithms of weight at most four in the odds of `b`. The weight-three part is twice the
corresponding fiber of the value at zero. The coefficient lists are found offline: the words come
from the symbol of the parametric integral, and the zeta coefficients from a fit against
quadrature that agrees to 26 digits. This file only defines the function.
-/

@[expose] public section

open Real QED.Polylog QED.Polylog.HPL QED.Polylog.ParamHPL

namespace QED.ThreeLoopE

/-- Coefficient of `1 / b` of the fiber function for `b < 1 / 2`, in the odds `b / (1 - b)`. -/
noncomputable def i7d1LowA : List (ℝ × List Letter) :=
  [(1, [.zero, .zero, .negOne, .zero]), (4, [.zero, .zero, .negOne, .negOne]),
    (4, [.zero, .zero, .one, .zero]), (-1, [.zero, .negOne, .zero, .zero]),
    (1, [.zero, .negOne, .zero, .negOne]), (-6, [.zero, .negOne, .negOne, .zero]),
    (2, [.zero, .negOne, .negOne, .negOne]), (1, [.negOne, .zero, .zero, .zero]),
    (6, [.negOne, .zero, .zero, .negOne]), (-1, [.negOne, .zero, .negOne, .zero]),
    (-10, [.negOne, .zero, .negOne, .negOne]), (3, [.negOne, .negOne, .zero, .zero]),
    (-6, [.negOne, .negOne, .zero, .negOne]), (2, [.negOne, .negOne, .negOne, .zero]),
    (8, [.negOne, .negOne, .negOne, .negOne]), (2, [.zero, .negOne, .zero]),
    (2, [.negOne, .zero, .negOne]), (-4, [.negOne, .negOne, .negOne]),
    (-1 / 6 * π ^ 2, [.zero, .negOne]), (1 / 2 * π ^ 2, [.negOne, .zero]),
    (1 / 6 * π ^ 2, [.negOne, .negOne])]

/-- Coefficient of `1 / (1 - b)` of the fiber function for `b < 1 / 2`. -/
noncomputable def i7d1LowB : List (ℝ × List Letter) :=
  [(-1, [.zero, .zero, .zero, .zero]), (-9, [.zero, .zero, .zero, .negOne]),
    (6, [.zero, .zero, .negOne, .zero]), (4, [.zero, .zero, .negOne, .negOne]),
    (-8, [.zero, .zero, .one, .zero]), (-6, [.zero, .negOne, .zero, .zero]),
    (4, [.zero, .negOne, .zero, .negOne]), (-2, [.zero, .negOne, .negOne, .zero]),
    (-4, [.zero, .negOne, .negOne, .negOne]), (3, [.negOne, .zero, .zero, .zero]),
    (11, [.negOne, .zero, .zero, .negOne]), (-6, [.negOne, .zero, .negOne, .zero]),
    (-8, [.negOne, .zero, .negOne, .negOne]), (8, [.negOne, .zero, .one, .zero]),
    (4, [.negOne, .negOne, .zero, .zero]), (-6, [.negOne, .negOne, .zero, .negOne]),
    (2, [.negOne, .negOne, .negOne, .zero]), (8, [.negOne, .negOne, .negOne, .negOne]),
    (-2, [.zero, .zero, .zero]), (-2, [.zero, .zero, .negOne]), (4, [.zero, .negOne, .negOne]),
    (2, [.negOne, .zero, .zero]), (2, [.negOne, .zero, .negOne]),
    (-4, [.negOne, .negOne, .negOne]), (1 / 2 * π ^ 2, [.zero, .zero]),
    (-5 / 3 * π ^ 2, [.zero, .negOne]), (1 / 2 * π ^ 2, [.negOne, .zero]),
    (2 / 3 * π ^ 2, [.negOne, .negOne]), (-1 * π ^ 2, [.zero]), (1 * π ^ 2, [.negOne]),
    (-2 * zeta3, [.zero]), (2 * zeta3, [.negOne]), (59 / 120 * π ^ 4, [])]

/-- Coefficient of `1 / (1 - b)` of the fiber function for `1 / 2 < b`, in the odds
`(1 - b) / b`. -/
noncomputable def i7d1HighA : List (ℝ × List Letter) :=
  [(2, [.zero, .negOne, .zero, .negOne]), (4, [.zero, .negOne, .negOne, .zero]),
    (-4, [.zero, .negOne, .negOne, .negOne]), (5, [.negOne, .zero, .zero, .negOne]),
    (-4, [.negOne, .zero, .negOne, .zero]), (8, [.negOne, .zero, .one, .zero]),
    (8, [.negOne, .negOne, .zero, .zero]), (-2, [.negOne, .negOne, .zero, .negOne]),
    (-10, [.negOne, .negOne, .negOne, .zero]), (8, [.negOne, .negOne, .negOne, .negOne]),
    (2, [.negOne, .zero, .negOne]), (4, [.negOne, .negOne, .zero]),
    (-4, [.negOne, .negOne, .negOne]), (4 / 3 * π ^ 2, [.zero, .negOne]),
    (-2 / 3 * π ^ 2, [.negOne, .negOne]), (4 / 3 * π ^ 2, [.negOne]), (8 * zeta3, [.negOne])]

/-- Coefficient of `1 / b` of the fiber function for `1 / 2 < b`. -/
noncomputable def i7d1HighB : List (ℝ × List Letter) :=
  [(-5, [.zero, .zero, .zero, .negOne]), (4, [.zero, .zero, .negOne, .negOne]),
    (-4, [.zero, .zero, .one, .zero]), (-3, [.zero, .negOne, .zero, .zero]),
    (5, [.zero, .negOne, .zero, .negOne]), (6, [.zero, .negOne, .negOne, .zero]),
    (-10, [.zero, .negOne, .negOne, .negOne]), (-3, [.negOne, .zero, .zero, .zero]),
    (-2, [.negOne, .zero, .zero, .negOne]), (-1, [.negOne, .zero, .negOne, .zero]),
    (2, [.negOne, .zero, .negOne, .negOne]), (7, [.negOne, .negOne, .zero, .zero]),
    (-2, [.negOne, .negOne, .zero, .negOne]), (-10, [.negOne, .negOne, .negOne, .zero]),
    (8, [.negOne, .negOne, .negOne, .negOne]), (-2, [.zero, .zero, .negOne]),
    (-2, [.zero, .negOne, .zero]), (4, [.zero, .negOne, .negOne]), (-2, [.negOne, .zero, .zero]),
    (2, [.negOne, .zero, .negOne]), (4, [.negOne, .negOne, .zero]),
    (-4, [.negOne, .negOne, .negOne]), (1 / 6 * π ^ 2, [.zero, .negOne]),
    (-1 / 2 * π ^ 2, [.negOne, .zero]), (-7 / 6 * π ^ 2, [.negOne, .negOne]),
    (1 / 3 * π ^ 2, [.negOne]), (4 * zeta3, [.negOne]), (-4 * zeta3, []), (-29 / 90 * π ^ 4, [])]

/-- The two rational factors of the fiber in the odds `s`, applied to two word combinations. -/
noncomputable def i7d1Odds (A B : List (ℝ × List Letter)) (s : ℝ) : ℝ :=
  (1 + s) / s * hplSum A s + (1 + s) * hplSum B s

/-- The closed form of the fiber of the derivative integral at `b`. -/
noncomputable def i7d1Fiber (b : ℝ) : ℝ :=
  if b < 1 / 2 then i7d1Odds i7d1LowA i7d1LowB (b / (1 - b))
  else i7d1Odds i7d1HighA i7d1HighB ((1 - b) / b)

end QED.ThreeLoopE
