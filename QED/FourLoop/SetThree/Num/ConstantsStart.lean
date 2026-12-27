/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Constants
public import QED.FourLoop.SetThree.Num.System.StartRows
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Group III, decimals: the start values of the closed system

The three numbers `startValue` contain the factor `vertexNorm 4 = 1 / 3072`. Without it they are
the numbers in `Constants`, so each of them times `3072 · 2 ^ 330` is an integer up to an error of
at most one.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.Constants

open QED.FourLoop.SetThree.Num.System

/-- The normalization at `d = 4`. -/
theorem vertexNorm_four : vertexNorm 4 = 1 / 3072 := by
  have h := QED.ThreeLoopE.SetEShp.setEConst_four
  rw [vertexNorm, Complex.ofReal_ofNat, h, Complex.ofReal_re]

/-- The integers for the three start values. -/
def startInt : Fin 3 → ℤ := ![startOneInt, startThreeInt, startSixInt]

/-- **The start values** times `3072 · 2 ^ 330`, up to an error of at most one. -/
theorem startValue_near (T : ℝ) (j : Fin 3) :
    |(2 : ℝ) ^ 330 * (3072 * startValue T j) - (startInt j : ℝ)| ≤ 1 := by
  have e (x : ℝ) : 3072 * (vertexNorm 4 * x) = x := by rw [vertexNorm_four]; ring
  fin_cases j
  · change |(2 : ℝ) ^ 330 * (3072 * (vertexNorm 4 * _)) - _| ≤ 1
    rw [e]; exact startOne_near
  · change |(2 : ℝ) ^ 330 * (3072 * (vertexNorm 4 * _)) - _| ≤ 1
    rw [e]; exact startThree_near
  · change |(2 : ℝ) ^ 330 * (3072 * (vertexNorm 4 * _)) - _| ≤ 1
    rw [e]; exact startSix_near

end QED.FourLoop.SetThree.Num.Constants
