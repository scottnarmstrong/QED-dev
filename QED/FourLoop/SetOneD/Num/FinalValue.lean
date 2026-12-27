/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.FinalEnd
public import QED.FourLoop.SetOneD.Num.ZeroValue

/-!
# The integral from the start values

`integral_near`: the integral of `(1 - y) V (y ^ 2 / (1 - y))` for a function `V` which belongs to
thirty functions with the system in `y` and has the start values of `startTable`, up to
`10 ^ (-60)`.
-/

@[expose] public section

open Set MeasureTheory
namespace QED.FourLoop.QuenchedLoop.Num
open QED.TwoLoop.UnitVPLink (photonVar)

/-- **The integral from the start values.** The function `V` has the first nine coefficients of
`startTable` at `s = 0`, and `G` are the thirty functions which belong to it. -/
theorem integral_near {G : ℝ → Fin 30 → ℝ} {V : ℝ → ℝ} {u : ℕ → ℝ} (hG : Input G V)
    (h : HasSeries V u) (hu : ∀ k : Fin 9, u k = startValue (startTable k)) :
    |(∫ y in Ioo (0 : ℝ) 1, (1 - y) * V (photonVar y)) - (Infinity.value : ℝ)| ≤ 1 / 10 ^ 60 :=
  numbers_of_start hG (Zero.start_near hG h hu)

end QED.FourLoop.QuenchedLoop.Num
end
