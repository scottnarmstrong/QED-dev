/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.RowBelow.Residual04_0_0
public import QED.FourLoop.GroupV.SetThree.RowBelow.Residual04_0_1
public import QED.FourLoop.GroupV.SetThree.RowBelow.Residual04_0_2
public import QED.FourLoop.GroupV.SetThree.RowBelow.Residual04_0_3
public import QED.FourLoop.GroupV.SetThree.RowBelow.Residual04_0_4
public import QED.FourLoop.GroupV.SetThree.RowBelow.Residual04_0_5
public import QED.FourLoop.GroupV.SetThree.RowBelow.Residual04_0_6
public import QED.FourLoop.GroupV.SetThree.RowBelow.Residual04_0_7
public import QED.FourLoop.GroupV.SetThree.RowBelow.Residual04_1_0
public import QED.FourLoop.GroupV.SetThree.RowBelow.Residual04_1_1

/-!
# The leg 4 of the row for `0 < t < 1`

On the leg 4, `15 / 16 ≤ t ≤ 1`, the row is given by the sum of two blocks of polynomials with
integer coefficients, divided by a power of `2`: for each function one polynomial for each power of
the logarithm.

The files `Residual04_…` compute the residual of the row in the system exactly and compare it with
the stored bound; `check4_0` and `check4_1` state the result. The module
`QED.FourLoop.GroupV.SetThree.RowBelow.Row` uses it.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.RowBelow

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

noncomputable section

/-- The residual of the block 0: all columns. -/
theorem residual4_0 : finPart system.all block4_0.L 0 = true := by
  rw [← List.drop_zero (l := system.all)]
  refine finPart_drop length_system (by decide) residual4_0_0 ?_
  refine finPart_drop length_system (by decide) residual4_0_1 ?_
  refine finPart_drop length_system (by decide) residual4_0_2 ?_
  refine finPart_drop length_system (by decide) residual4_0_3 ?_
  refine finPart_drop length_system (by decide) residual4_0_4 ?_
  refine finPart_drop length_system (by decide) residual4_0_5 ?_
  refine finPart_drop length_system (by decide) residual4_0_6 ?_
  exact finPart_last length_system (by decide) residual4_0_7

/-- **The test of the block 0.** -/
theorem check4_0 : block4_0.finCheck size [] system.all leadSum entrySum = true :=
  finCheck_of_parts (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) residual4_0

/-- The residual of the block 1: all columns. -/
theorem residual4_1 : finPart system.all block4_1.L 0 = true := by
  rw [← List.drop_zero (l := system.all)]
  refine finPart_drop length_system (by decide) residual4_1_0 ?_
  refine finPart_drop length_system (by decide) residual4_1_1 ?_
  refine finPart_drop length_system (by decide) residual4_1_2 ?_
  refine finPart_drop length_system (by decide) residual4_1_3 ?_
  refine finPart_drop length_system (by decide) residual4_1_4 ?_
  exact finPart_last length_system (by decide) residual4_1_5

/-- **The test of the block 1.** -/
theorem check4_1 : block4_1.finCheck size [] system.all leadSum entrySum = true :=
  finCheck_of_parts (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) residual4_1

end

end QED.FourLoop.GroupV.SetThree.RowBelow
