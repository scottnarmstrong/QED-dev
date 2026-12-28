/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerGroup
import QED.FourLoop.LoopD.NumD.Assembly
import Mathlib.Tactic.NormNum

/-!
# Group IV(d): the decimals of the coefficient

`coefficientIVd_decimals` gives the coefficient of the four-loop group IV(d) with an error of at
most `10⁻⁵⁰`. The proof takes the exact formula of the coefficient as a limit of values of integrals
in the dimension `d`, reduces it at `d = 4` to functions of the mass of the closed loop which solve
a linear system of differential equations and are known at infinity, and follows an approximate
solution of the adjoint system from the mass `1` to infinity (`NumD.Assembly.near_decimal`). The
certificates and the tests are evaluated by the kernel. The approximate solution is data; nothing is
assumed about it.
-/

public section

open QED.FourLoop.InnerLight QED.OrderNine QED.OrderNine.Campaign

namespace QED.FourLoop.LoopD.NumD

/-- **The decimals of group IV(d).** The coefficient `a1EightSetIVd` of `(α/π)⁴`, with an error of
at most `10⁻⁵⁰`. -/
theorem coefficientIVd_decimals :
    |a1EightSetIVd - (-0.9906072608645523150411824758677619502137030203763828220)| ≤
      1 / 10 ^ 50 := by
  have h := Assembly.near_decimal (coefficient_IVd_iff.2 rfl)
  have e : ((Row.decimal : ℚ) : ℝ) =
      (-0.9906072608645523150411824758677619502137030203763828220) := by
    rw [Row.decimal]; norm_num
  rwa [e] at h

/-- Every coefficient of group IV(d) has these decimals. -/
theorem coefficient_IVd_near {A : ℝ} (hA : IsOrderNineLimit (fun C g => IsSetIVd C g) A) :
    |A - (-0.9906072608645523150411824758677619502137030203763828220)| ≤ 1 / 10 ^ 50 :=
  coefficient_IVd_iff.1 hA ▸ coefficientIVd_decimals

end QED.FourLoop.LoopD.NumD

end
