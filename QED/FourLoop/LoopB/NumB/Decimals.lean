/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopGroupB
import QED.FourLoop.LoopB.NumB.Assembly
import Mathlib.Tactic.NormNum

/-!
# Group IV(b): the decimals of the coefficient

`coefficientIVb_decimals` gives the coefficient of the four-loop group IV(b) with an error of at
most `10⁻⁵⁰`. The proof takes the exact formula of the coefficient as a limit of values of integrals
in the dimension `d`, reduces it at `d = 4` to functions of the mass of the closed loop which solve a
linear system of differential equations and are known at infinity, and follows an approximate
solution of the adjoint system from the mass `1` to infinity (`NumB.Assembly.near_decimal`). The
certificates and the tests are evaluated by the kernel. The approximate solution is data; nothing is
assumed about it.
-/

public section

open QED.OrderNine QED.OrderNine.Campaign

namespace QED.FourLoop.LoopB.NumB

/-- **The decimals of group IV(b).** The coefficient `a1EightSetIVb` of `(α/π)⁴`, with an error of
at most `10⁻⁵⁰`. -/
theorem coefficientIVb_decimals :
    |a1EightSetIVb - 0.8222844858110343467198940487995984226061548580473461053| ≤ 1 / 10 ^ 50 := by
  have h := Assembly.near_decimal (coefficient_IVb_iff.2 rfl)
  have e : ((Row.decimal : ℚ) : ℝ) =
      0.8222844858110343467198940487995984226061548580473461053 := by
    rw [Row.decimal]; norm_num
  rwa [e] at h

/-- Every coefficient of group IV(b) has these decimals. -/
theorem coefficient_IVb_near {A : ℝ} (hA : IsOrderNineLimit (fun C g => IsSetIVb C g) A) :
    |A - 0.8222844858110343467198940487995984226061548580473461053| ≤ 1 / 10 ^ 50 :=
  coefficient_IVb_iff.1 hA ▸ coefficientIVb_decimals

end QED.FourLoop.LoopB.NumB

end
