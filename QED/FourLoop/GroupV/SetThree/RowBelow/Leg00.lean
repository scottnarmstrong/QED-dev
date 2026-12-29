/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.RowBelow.Residual00_0_0
public import QED.FourLoop.GroupV.SetThree.RowBelow.Residual00_0_1
public import QED.FourLoop.GroupV.SetThree.RowBelow.Residual00_0_2
public import QED.FourLoop.GroupV.SetThree.RowBelow.Residual00_0_3
public import QED.FourLoop.GroupV.SetThree.RowBelow.Residual00_0_4
public import QED.FourLoop.GroupV.SetThree.RowBelow.Residual00_0_5
public import QED.FourLoop.GroupV.SetThree.RowBelow.Residual00_0_6
public import QED.FourLoop.GroupV.SetThree.RowBelow.Residual00_0_7
public import QED.FourLoop.GroupV.SetThree.RowBelow.Residual00_1_0
public import QED.FourLoop.GroupV.SetThree.RowBelow.Residual00_1_1

/-!
# The leg 0 of the row for `0 < t < 1`

On the leg 0, `0 ≤ t ≤ 3 / 16`, the row is given by the sum of two blocks of polynomials with
integer coefficients, divided by a power of `2`: for each function one polynomial for each power of
the logarithm.

The files `Residual00_…` compute the residual of the row in the system exactly and compare it with
the stored bound; `check0_0` and `check0_1` state the result. The module
`QED.FourLoop.GroupV.SetThree.RowBelow.Row` uses it. The conditions at `t = 0` use it in the form
of `small0_0` and `small0_1`.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.RowBelow

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

noncomputable section

/-- The residual of the block 0: all columns. -/
theorem residual0_0 : finPart system.all block0_0.L 0 = true := by
  rw [← List.drop_zero (l := system.all)]
  refine finPart_drop length_system (by decide) residual0_0_0 ?_
  refine finPart_drop length_system (by decide) residual0_0_1 ?_
  refine finPart_drop length_system (by decide) residual0_0_2 ?_
  refine finPart_drop length_system (by decide) residual0_0_3 ?_
  refine finPart_drop length_system (by decide) residual0_0_4 ?_
  refine finPart_drop length_system (by decide) residual0_0_5 ?_
  refine finPart_drop length_system (by decide) residual0_0_6 ?_
  exact finPart_last length_system (by decide) residual0_0_7

/-- **The test of the block 0.** -/
theorem check0_0 : block0_0.finCheck size [] system.all leadSum entrySum = true :=
  finCheck_of_parts (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) residual0_0

/-- **The residual of the block 0 is small.** -/
theorem small0_0 : block0_0.FinOk system.all (fun _ : Fin size => 0) ∧ block0_0.FinPow :=
  block0_0.finCheck_sound check0_0 sumTest_system fun _ => rfl

/-- The residual of the block 1: all columns. -/
theorem residual0_1 : finPart system.all block0_1.L 0 = true := by
  rw [← List.drop_zero (l := system.all)]
  refine finPart_drop length_system (by decide) residual0_1_0 ?_
  refine finPart_drop length_system (by decide) residual0_1_1 ?_
  refine finPart_drop length_system (by decide) residual0_1_2 ?_
  refine finPart_drop length_system (by decide) residual0_1_3 ?_
  refine finPart_drop length_system (by decide) residual0_1_4 ?_
  exact finPart_last length_system (by decide) residual0_1_5

/-- **The test of the block 1.** -/
theorem check0_1 : block0_1.finCheck size [] system.all leadSum entrySum = true :=
  finCheck_of_parts (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) residual0_1

/-- **The residual of the block 1 is small.** -/
theorem small0_1 : block0_1.FinOk system.all (fun _ : Fin size => 0) ∧ block0_1.FinPow :=
  block0_1.finCheck_sound check0_1 sumTest_system fun _ => rfl

end

end QED.FourLoop.GroupV.SetThree.RowBelow
