/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.Basic

/-!
# The finite checks for the derivatives of the masters 0 to 4

Generated file. `high a`: the higher orders of the multipliers of the masters in the derivative of the
master `a`, from the order `depth a + 1` in `d - 4` on. `check a`: the finite check for the reductions
`red` and `slope a`.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.FinStep

/-- The higher orders of the multipliers for the master 0. -/
def high0 : List PEnt := []

/-- **The finite check for the master 0.** -/
theorem check0 : stepOk 0 1 4 1 [] 1 slope0 (System.dNat.getD 0 []) high0 = true := by
  decide +kernel

/-- The higher orders of the multipliers for the master 1. -/
def high1 : List PEnt := []

/-- **The finite check for the master 1.** -/
theorem check1 : stepOk 68 6 7 8 [1, 1, 0, 0, 0, 0] 3 slope1 (System.dNat.getD 1 []) high1 = true
    := by
  decide +kernel

/-- The higher orders of the multipliers for the master 2. -/
def high2 : List PEnt := []

/-- **The finite check for the master 2.** -/
theorem check2 : stepOk 65 5 7 1 [1, 1, 0, 0, 1, 0] 3 slope2 (System.dNat.getD 2 []) high2 = true
    := by
  decide +kernel

/-- The higher orders of the multipliers for the master 3. -/
def high3 : List PEnt := []

/-- **The finite check for the master 3.** -/
theorem check3 : stepOk 0 1 6 1 [] 3 slope3 (System.dNat.getD 3 []) high3 = true := by
  decide +kernel

/-- The higher orders of the multipliers for the master 4. -/
def high4 : List PEnt := []

/-- **The finite check for the master 4.** -/
theorem check4 : stepOk 66 7 9 64 [3, 1, 0, 0, 0, 0, 1] 3 slope4 (System.dNat.getD 4 []) high4 =
    true := by
  decide +kernel

end QED.FourLoop.SetThree.Num.FinStep

end
