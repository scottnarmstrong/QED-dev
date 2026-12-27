/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.ChangeVar
public import QED.FourLoop.SetOneD.Num.FinalValue

/-!
# The numbers

`numbers`: for the matrix of `Red.reduction` and the start values `startTable`, the integral of the
first component of a solution of the limit system is `Infinity.value`, up to `10 ^ (-60)`.
-/

@[expose] public section

open Set MeasureTheory
namespace QED.FourLoop.QuenchedLoop.Num
open QED.FourLoop.QuenchedLoop.Copies

/-- **The integral of the first component of a solution of the limit system.** The hypotheses are
the growth at infinity and the first nine coefficients of the power series at `s = 0`. -/
theorem numbers (ρ : ℝ → ℝ) (z : ℝ) :
    Numbers (Red.reduction ρ z) startTable (Infinity.value : ℝ) (1 / 10 ^ 60) :=
  fun _ _ hF hg hV hu => integral_near (input_gauged hF hg) hV hu

end QED.FourLoop.QuenchedLoop.Num
end
