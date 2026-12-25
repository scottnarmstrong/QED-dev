/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace QED.ThreeLoop

/-- (Mu₁) The renormalized one-loop vacuum polarization `Π̂⁽²⁾(s) = 2 ∫₀¹ t(1-t) ln(1 + t(1-t)s) dt`
at the Euclidean `s = k²/M²` in units of the loop mass `M`, coefficient of `α/π` (Srednicki
(62.25)). -/
noncomputable def piHatTwo (s : ℝ) : ℝ :=
  2 * ∫ t in (0 : ℝ)..1, t * (1 - t) * Real.log (1 + t * (1 - t) * s)

end QED.ThreeLoop

end
