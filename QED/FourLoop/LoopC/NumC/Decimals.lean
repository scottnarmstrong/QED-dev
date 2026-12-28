/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.OpenGroup
import QED.FourLoop.LoopC.NumC.Assembly
import Mathlib.Tactic.NormNum

/-!
# Group IV(c): the decimals of the coefficient

`coefficientIVc_decimals` gives the coefficient of the four-loop group IV(c) with an error of at
most `10⁻⁵⁰`. The proof takes the exact formula of the coefficient as a limit of values of integrals
in the dimension `d`, reduces it at `d = 4` to functions of the mass of the closed loop which solve
a linear system of differential equations and are known at infinity, and follows an approximate
solution of the adjoint system from the mass `1` to infinity (`NumC.Assembly.near_decimal`). The
certificates and the tests are evaluated by the kernel. The approximate solution is data; nothing is
assumed about it.
-/

public section

open QED.FourLoop.OpenPhoton QED.OrderNine QED.OrderNine.Campaign

namespace QED.FourLoop.LoopC.NumC

/-- **The decimals of group IV(c).** The coefficient `a1EightSetIVc` of `(α/π)⁴`, with an error of
at most `10⁻⁵⁰`. -/
theorem coefficientIVc_decimals :
    |a1EightSetIVc - (-1.1388228764599745055631544311811117074240321807173871074)| ≤
      1 / 10 ^ 50 := by
  have h := Assembly.near_decimal (coefficient_IVc_iff.2 rfl)
  have e : ((Row.decimal : ℚ) : ℝ) =
      (-1.1388228764599745055631544311811117074240321807173871074) := by
    rw [Row.decimal]; norm_num
  rwa [e] at h

/-- Every coefficient of group IV(c) has these decimals. -/
theorem coefficient_IVc_near {A : ℝ} (hA : IsOrderNineLimit (fun C g => IsSetIVc C g) A) :
    |A - (-1.1388228764599745055631544311811117074240321807173871074)| ≤ 1 / 10 ^ 50 :=
  coefficient_IVc_iff.1 hA ▸ coefficientIVc_decimals

end QED.FourLoop.LoopC.NumC

end
