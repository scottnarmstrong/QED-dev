/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.Basic

/-!
# The finite checks for the derivatives of the masters 60 to 64

Generated file. `high a`: the higher orders of the multipliers of the masters in the derivative of the
master `a`, from the order `depth a + 1` in `d - 4` on. `check a`: the finite check for the reductions
`red` and `slope a`.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.FinStep

/-- The higher orders of the multipliers for the master 60. -/
def high60 : List PEnt := []

/-- **The finite check for the master 60.** -/
theorem check60 : stepOk 0 1 5 1 [] 2 slope60 (System.dNat.getD 60 []) high60 = true := by
  decide +kernel

/-- The higher orders of the multipliers for the master 61. -/
def high61 : List PEnt := []

/-- **The finite check for the master 61.** -/
theorem check61 : stepOk 0 1 5 1 [] 2 slope61 (System.dNat.getD 61 []) high61 = true := by
  decide +kernel

/-- The higher orders of the multipliers for the master 62. -/
def high62 : List PEnt := []

/-- **The finite check for the master 62.** -/
theorem check62 : stepOk 65 3 4 1 [0, 0, 0, 0, 0, 0] 1 slope62 (System.dNat.getD 62 []) high62 =
    true := by
  decide +kernel

/-- The higher orders of the multipliers for the master 63. -/
def high63 : List PEnt := []

/-- **The finite check for the master 63.** -/
theorem check63 : stepOk 65 3 4 1 [0, 0, 0, 0, 0, 0] 1 slope63 (System.dNat.getD 63 []) high63 =
    true := by
  decide +kernel

/-- The higher orders of the multipliers for the master 64. -/
def high64 : List PEnt := []

/-- **The finite check for the master 64.** -/
theorem check64 : stepOk 70 14 10 128 [5, 3, 0, 0, 4, 0] 2 slope64 (System.dNat.getD 64 []) high64
    = true := by
  decide +kernel

end QED.FourLoop.SetThree.Num.FinStep

end
