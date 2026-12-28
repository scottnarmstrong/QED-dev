/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.GroupTheorem
import QED.FourLoop.LoopA.NumA.Value50
import QED.FourLoop.LoopA.SystemEquations
import QED.FourLoop.LoopA.TargetEquation

/-!
# Group IV(a): the decimals of the coefficient

`coefficientIVa_decimals` gives the coefficient of the four-loop group IV(a) with an error of at
most `10⁻⁵⁰`. The proof writes the coefficient as an integral over the mass of one photon. The
integrand is a combination of functions of this mass which solve a linear system of differential
equations. An approximate solution of the adjoint system is followed from infinity to the mass `0`.
The certificates and the tests are evaluated by the kernel. The approximate solution is data;
nothing is assumed about it.
-/

public section

open QED.TotalProof.Lbl (a1EightSetIVa)
open QED.FourLoop.Link

namespace QED.FourLoop.LoopA.NumA

/-- **The decimals of group IV(a).** The coefficient `a1EightSetIVa` of `(α/π)⁴`, with an error of
at most `10⁻⁵⁰`. -/
theorem coefficientIVa_decimals :
    |a1EightSetIVa - 0.5988420720314218204646495132017477278361449958473783923| ≤ 1 / 10 ^ 50 := by
  have h := abs_a1EightSetIVa_sub_decimal_le_of_eqns (fun _ hT i => fn_eqn hT i)
    (fun _ hT => target_eq hT)
  have e : (5988420720314218204646495132017477278361449958473783923 / 10 ^ 55 : ℝ) =
      0.5988420720314218204646495132017477278361449958473783923 := by
    norm_num
  rwa [e] at h

/-- Every coefficient of group IV(a) has these decimals. -/
theorem coefficient_IVa_near {A : ℝ} (hA : IsOrderNineLimit (fun C g => IsSetIVa C g) A) :
    |A - 0.5988420720314218204646495132017477278361449958473783923| ≤ 1 / 10 ^ 50 :=
  coefficient_IVa_iff.1 hA ▸ coefficientIVa_decimals

end QED.FourLoop.LoopA.NumA

end
