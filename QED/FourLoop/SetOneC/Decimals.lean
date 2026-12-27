/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.NumPanel0
public import QED.FourLoop.SetOneC.NumPanelEndJoin

/-!
# Group I(c): the decimals of the coefficient

`coefficientIc_near` gives the coefficient of the four-loop group I(c) with an error of at most
`10⁻⁵¹`. The proof takes the exact reduction of the coefficient to a linear system of differential
equations, approximate polynomial solutions of the system on seven intervals, and finite tests on
their integer coefficients (`Num.Digits.value_of_tests`). The tests are evaluated by the kernel. The
approximate solutions are data; nothing is assumed about them.
-/

@[expose] public section

namespace QED.FourLoop.DressedLoop

open Num

/-- **The decimals of group I(c).** The coefficient `coefficientIc` of `(α/π)⁴`, with an error of at
most `10⁻⁵¹`. -/
theorem coefficientIc_near :
    |coefficientIc - 0.0111309139875173888309565009205701481234460640064101| ≤ 1 / 10 ^ 51 := by
  have h := Digits.value_of_tests Panel0.tests PanelEnd.tests Panel0.joins PanelEnd.joins
    PanelEnd.value_bound
  norm_num at h ⊢
  exact h

/-- Every coefficient of group I(c) has these decimals. -/
theorem coefficient_Ic_near {A : ℝ}
    (hA : IsOrderNinePhotonShareLimit (fun C g => IsSetIc C g ∨ IsDressedLoopInsertion C g)
      (fun P D σ => IsDressedVPShareOnShell P (electronFlavors P) D σ) A) :
    |A - 0.0111309139875173888309565009205701481234460640064101| ≤ 1 / 10 ^ 51 :=
  coefficient_Ic_iff.1 hA ▸ coefficientIc_near

end QED.FourLoop.DressedLoop

end
