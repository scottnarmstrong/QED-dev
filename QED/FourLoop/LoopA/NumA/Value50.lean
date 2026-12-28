/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.NumA.Row.Value
public import QED.FourLoop.SetFour.GroupTheorem

/-!
# Group IV(a) with 50 decimals, from the differential equations

The coefficient of group IV(a) is the limit at infinity of the integral over the photon mass
(`tendsto_massInt`), and the row gives this limit. The theorems of this file have two hypotheses:
`FnEqns`, the differential equations of the 57 functions, and `TargetEqn`, the equation which
expresses the light-by-light coefficient with one massive photon by these functions.

* `abs_a1EightSetIVa_sub_le_of_eqns`: the coefficient and the value of the row;
* `value_near`: the value of the row, rounded to 55 decimals;
* `coefficient_decimals_of_eqns`: **the coefficient of group IV(a) to 50 decimals**.
-/

@[expose] public section

namespace QED.FourLoop.LoopA.NumA

open QED.FourLoop.Link
open QED.TotalProof.Lbl (a1EightSetIVa)

/-- **The coefficient of group IV(a) and the value of the row**, from the equations of the
functions and of the target. -/
theorem abs_a1EightSetIVa_sub_le_of_eqns (hF : FnEqns) (hH : TargetEqn) :
    |a1EightSetIVa - Row.value| ≤ 1 / (2 * 10 ^ 50) :=
  Row.abs_massInt_limit_sub_le hF hH tendsto_massInt

/-- The value of the row, rounded to 55 decimals. -/
noncomputable def decimal : ℚ :=
  5988420720314218204646495132017477278361449958473783923 / 10 ^ 55

theorem value_near : |Row.value - decimal| ≤ 1 / 10 ^ 55 := by
  decide +kernel

/-- The coefficient of group IV(a) to 50 decimals, from the two systems of equations. -/
theorem abs_a1EightSetIVa_sub_decimal_le_of_eqns (hF : FnEqns) (hH : TargetEqn) :
    |a1EightSetIVa - 5988420720314218204646495132017477278361449958473783923 / 10 ^ 55| ≤
      1 / 10 ^ 50 := by
  have h1 := abs_a1EightSetIVa_sub_le_of_eqns hF hH
  have h2 : ((|Row.value - decimal| : ℚ) : ℝ) ≤ ((1 / 10 ^ 55 : ℚ) : ℝ) :=
    Rat.cast_le.2 value_near
  rw [decimal] at h2
  push_cast at h2
  refine (abs_sub_le _ (Row.value : ℝ) _).trans ((add_le_add h1 h2).trans ?_)
  norm_num

/-- **The coefficient of group IV(a) to 50 decimals**, from the equations of the functions and of
the target. -/
theorem coefficient_decimals_of_eqns (hF : FnEqns) (hH : TargetEqn) {A : ℝ}
    (hA : IsOrderNineLimit (fun C g => IsSetIVa C g) A) :
    |A - 5988420720314218204646495132017477278361449958473783923 / 10 ^ 55| ≤
      1 / 10 ^ 50 :=
  coefficient_IVa_iff.1 hA ▸ abs_a1EightSetIVa_sub_decimal_le_of_eqns hF hH

end QED.FourLoop.LoopA.NumA
