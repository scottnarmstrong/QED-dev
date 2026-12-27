/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.GroupTheoremFinal
import QED.FourLoop.SetOneD.Num.Decimals
import Mathlib.Tactic.Linarith

/-!
# Group I(d): the decimals of the coefficient

`coefficientId_decimals` gives the coefficient of the four-loop group I(d) with an error of at most
`2 * 10⁻⁶⁰`. The proof takes the exact reduction of the coefficient to a linear system of
differential equations and to the start values of its solution, and approximate polynomial solutions
of the system with finite tests on their integer coefficients (`Num.coefficientId_near`). The
certificates and the tests are evaluated by the kernel. The approximate solutions are data; nothing
is assumed about them.
-/

public section

open QED.FourLoop.Nested

namespace QED.FourLoop.QuenchedLoop

/-- **The decimals of group I(d).** The coefficient `coefficientId` of `(α/π)⁴`, with an error of at
most `2 * 10⁻⁶⁰`. -/
theorem coefficientId_decimals :
    |coefficientId - 0.049513202559526235110472234651204851710453970905483753987023| ≤
      2 / 10 ^ 60 := by
  have h := Num.coefficientId_near
  rw [Num.firstPart, Num.secondPart, abs_le] at h
  push_cast at h
  rw [abs_le]
  constructor <;> linarith only [h.1, h.2]

/-- Every coefficient of group I(d) has these decimals. -/
theorem coefficient_Id_near {A : ℝ}
    (hA : IsOrderNinePartsLimit (fun _ : Unit => fun C g => IsSetId C g)
      (fun P D E => ∃ τ, IsQuenchedVPShareOnShell P (electronFlavors P) D τ ∧
        E = fun _ => withPhotonShare D τ) A) :
    |A - 0.049513202559526235110472234651204851710453970905483753987023| ≤ 2 / 10 ^ 60 :=
  coefficient_Id_iff.1 hA ▸ coefficientId_decimals

end QED.FourLoop.QuenchedLoop

end
