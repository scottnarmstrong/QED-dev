/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.GroupTheorem
import QED.FourLoop.SetThree.Num.Closing
import Mathlib.Tactic.NormNum

/-!
# Group III: the decimals of the coefficient

`coefficientIII_decimals` gives the coefficient of the four-loop group III with an error of at most
`10⁻⁵⁰`. The proof takes the exact reduction of the coefficient to a linear system of differential
equations, whose admitted solution is fixed by its behaviour at the singular points, and approximate
polynomial solutions of the system with finite tests on their integer coefficients
(`Num.coefficientIII_near`). The certificates and the tests are evaluated by the kernel. The
approximate solutions are data; nothing is assumed about them.
-/

public section

namespace QED.FourLoop.SetThree

/-- **The decimals of group III.** The coefficient `coefficientIII` of `(α/π)⁴`, with an error of at
most `10⁻⁵⁰`. -/
theorem coefficientIII_decimals :
    |coefficientIII - 1.4176872207118167212896498494741339359777867083841036| ≤ 1 / 10 ^ 50 := by
  have h := Num.coefficientIII_near
  have e : ((Num.numValue : ℚ) : ℝ) = 1.4176872207118167212896498494741339359777867083841036 := by
    rw [Num.numValue]; norm_num
  rwa [e, zpow_neg, zpow_natCast, ← one_div] at h

/-- Every coefficient of group III has these decimals. -/
theorem coefficient_III_near {A : ℝ}
    (hA : IsOrderNinePartsLimit (fun a : GroupIIIPart => a.graphs) IsGroupIIIData A) :
    |A - 1.4176872207118167212896498494741339359777867083841036| ≤ 1 / 10 ^ 50 :=
  coefficient_III_iff.1 hA ▸ coefficientIII_decimals

end QED.FourLoop.SetThree

end
