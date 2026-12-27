/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceNumber
import QED.FourLoop.SetTwoB.TwinEndNearValue

/-!
# The decimals of group II(b)

The coefficient of `(α / π) ^ 4` of group II(b), with an error of at most `1 / 10 ^ 44`. The proof
takes the reduction of the coefficient to a linear system of differential equations, approximate
solutions of the system, and finite tests on their integer coefficients, which the kernel
evaluates. The approximate solutions are data; nothing is assumed about them.
-/

@[expose] public section

namespace QED.ChainPilot.Twin.Space

/-- **The coefficient of group II(b).** The group has a coefficient, and every coefficient of the
group agrees with `decimalValue` up to `1 / 10 ^ 44`. -/
theorem group_value : (∃ A, Coefficient A) ∧
    ∀ A, Coefficient A → |A - decimalValue| ≤ 1 / 10 ^ 44 :=
  group_value_of (EndNear.near_end (by unfold highValue; decide +kernel))

/-- **The decimals of group II(b)**, for every coefficient of the group. -/
theorem coefficient_IIb_near {A : ℝ}
    (hA : FourLoop.IsOrderNineShareLimitAt 1
      (fun C g => FourLoop.IsSetIIb C g ∨ FourLoop.IsLevelOneVPInsertion C g)
      (fun P D s => ThreeLoop.IsVPShareOnShell P (FourLoop.electronFlavors P) D s) A) :
    |A - -0.027675227696748088219826119099300416292261147| ≤ 1 / 10 ^ 44 :=
  decimals_of group_value.2 hA

end QED.ChainPilot.Twin.Space

end
