/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2Real
public import QED.ThreeLoopD.SetDMastersI5C2Tz

/-!
# Harmonic polylogarithm expression for the second kernel coefficient
-/

@[expose] public section

open Set Real QED.Polylog QED.Polylog.HPL QED.Polylog.HPL.Letter

namespace QED.ThreeLoopD

/-- The HPL expression to be compared with the rescaled second kernel coefficient. -/
noncomputable def i5K2x (x : ℝ) : ℝ :=
  (1 / 6 * π ^ 2 + 2 * zeta3) * hpl [one] x +
  ((π ^ 2) / (6)) * hpl [zero, negOne] x +
  (-1 / 6 * π ^ 2 + 2) * hpl [zero, one] x +
  (1 / 6 * π ^ 2 - 2) * hpl [one, zero] x +
  (-1) * hpl [zero, negOne, zero] x +
  (-2) * hpl [zero, negOne, one] x +
  (2) * hpl [zero, zero, negOne] x +
  (1) * hpl [zero, zero, one] x +
  (-2) * hpl [zero, one, negOne] x +
  (1) * hpl [zero, one, zero] x +
  (2) * hpl [zero, one, one] x +
  (6) * hpl [one, zero, negOne] x +
  (-1) * hpl [one, zero, zero] x +
  (2) * hpl [zero, negOne, negOne, zero] x +
  (4) * hpl [zero, negOne, negOne, one] x +
  (2) * hpl [zero, negOne, zero, negOne] x +
  (-1) * hpl [zero, negOne, zero, zero] x +
  (-2) * hpl [zero, negOne, zero, one] x +
  (4) * hpl [zero, negOne, one, negOne] x +
  (-2) * hpl [zero, negOne, one, zero] x +
  (-4) * hpl [zero, negOne, one, one] x +
  (-16) * hpl [zero, zero, negOne, negOne] x +
  (3) * hpl [zero, zero, negOne, zero] x +
  (8) * hpl [zero, zero, zero, negOne] x +
  (-1) * hpl [zero, zero, zero, one] x +
  (-1) * hpl [zero, zero, one, zero] x +
  (2) * hpl [zero, zero, one, one] x +
  (4) * hpl [zero, one, negOne, negOne] x +
  (-2) * hpl [zero, one, negOne, zero] x +
  (-4) * hpl [zero, one, negOne, one] x +
  (-4) * hpl [zero, one, zero, negOne] x +
  (1) * hpl [zero, one, zero, zero] x +
  (4) * hpl [zero, one, zero, one] x +
  (-4) * hpl [zero, one, one, negOne] x +
  (4) * hpl [zero, one, one, one] x +
  (-36) * hpl [one, zero, negOne, negOne] x +
  (10) * hpl [one, zero, negOne, zero] x +
  (8) * hpl [one, zero, negOne, one] x +
  (22) * hpl [one, zero, zero, negOne] x +
  (-1) * hpl [one, zero, zero, zero] x +
  (-4) * hpl [one, zero, zero, one] x +
  (8) * hpl [one, zero, one, negOne] x +
  (-4) * hpl [one, zero, one, zero] x +
  (4) * hpl [one, one, zero, one] x +
  (-4) * hpl [one, one, one, zero] x


/-- Radial coefficient with the second kernel term expressed in harmonic polylogarithms. -/
noncomputable def i5G2x (x : ℝ) : ℝ :=
  let L := 2 * log (1 - x) - log x
  let b := 2 + log x * (1 + x) / (1 - x)
  (L ^ 2 / 2 - L * b + i13Be2x x) * i5F0 x + (-L + b) * i5K1x x + i5K2x x

/-- The radial expression after distributing the HPL shuffle products. -/
noncomputable def i5G2Linear (x : ℝ) : ℝ :=
  (1 / 2 * π ^ 2 + 2 * zeta3) * hpl [one] x +
  ((π ^ 2) / (6)) * hpl [zero, negOne] x +
  (8) * hpl [zero, one] x +
  ((-24 * x - 2 * π ^ 2 + 24) / (3 * x - 3)) * hpl [one, zero] x +
  ((2 * π ^ 2) / (3)) * hpl [one, one] x +
  (-3) * hpl [zero, negOne, zero] x +
  (-6) * hpl [zero, negOne, one] x +
  (6) * hpl [zero, zero, negOne] x +
  ((3 * x - 15) / (x - 1)) * hpl [zero, zero, one] x +
  (-6) * hpl [zero, one, negOne] x +
  (3) * hpl [zero, one, zero] x +
  (18) * hpl [zero, one, one] x +
  (18) * hpl [one, zero, negOne] x +
  ((-3 * x + 15) / (x - 1)) * hpl [one, zero, zero] x +
  (-12) * hpl [one, one, zero] x +
  ((4 * x + 4) / (x - 1)) * hpl [negOne, zero, zero, one] x +
  ((-4 * x - 4) / (x - 1)) * hpl [negOne, one, zero, zero] x +
  (2) * hpl [zero, negOne, negOne, zero] x +
  (4) * hpl [zero, negOne, negOne, one] x +
  (2) * hpl [zero, negOne, zero, negOne] x +
  ((-x + 5) / (x - 1)) * hpl [zero, negOne, zero, zero] x +
  ((-2 * x + 10) / (x - 1)) * hpl [zero, negOne, zero, one] x +
  (4) * hpl [zero, negOne, one, negOne] x +
  ((-2 * x + 10) / (x - 1)) * hpl [zero, negOne, one, zero] x +
  (-12) * hpl [zero, negOne, one, one] x +
  (-16) * hpl [zero, zero, negOne, negOne] x +
  (3) * hpl [zero, zero, negOne, zero] x +
  ((4 * x + 4) / (x - 1)) * hpl [zero, zero, negOne, one] x +
  ((8 * x - 20) / (x - 1)) * hpl [zero, zero, zero, negOne] x +
  ((-7 * x - 17) / (x - 1)) * hpl [zero, zero, zero, one] x +
  ((4 * x + 4) / (x - 1)) * hpl [zero, zero, one, negOne] x +
  ((-3 * x - 9) / (x - 1)) * hpl [zero, zero, one, zero] x +
  ((6 * x - 30) / (x - 1)) * hpl [zero, zero, one, one] x +
  (4) * hpl [zero, one, negOne, negOne] x +
  ((-2 * x + 10) / (x - 1)) * hpl [zero, one, negOne, zero] x +
  (-12) * hpl [zero, one, negOne, one] x +
  ((-8) / (x - 1)) * hpl [zero, one, zero, negOne] x +
  ((3 * x + 1) / (x - 1)) * hpl [zero, one, zero, zero] x +
  ((8 * x - 20) / (x - 1)) * hpl [zero, one, zero, one] x +
  (-12) * hpl [zero, one, one, negOne] x +
  ((4 * x - 8) / (x - 1)) * hpl [zero, one, one, zero] x +
  (28) * hpl [zero, one, one, one] x +
  ((-4 * x - 4) / (x - 1)) * hpl [one, negOne, zero, zero] x +
  (-36) * hpl [one, zero, negOne, negOne] x +
  ((6 * x - 22) / (x - 1)) * hpl [one, zero, negOne, zero] x +
  (16) * hpl [one, zero, negOne, one] x +
  ((26 * x - 50) / (x - 1)) * hpl [one, zero, zero, negOne] x +
  ((5 * x + 19) / (x - 1)) * hpl [one, zero, zero, zero] x +
  (-4) * hpl [one, zero, zero, one] x +
  (16) * hpl [one, zero, one, negOne] x +
  ((-4 * x + 12) / (x - 1)) * hpl [one, zero, one, zero] x +
  (8) * hpl [one, zero, one, one] x +
  (24) * hpl [one, one, zero, negOne] x +
  ((-4 * x + 20) / (x - 1)) * hpl [one, one, zero, zero] x +
  (-16) * hpl [one, one, one, zero] x

end QED.ThreeLoopD
