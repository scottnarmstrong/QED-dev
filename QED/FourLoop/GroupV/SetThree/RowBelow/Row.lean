/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.RowBelow.Joints
public import QED.FourLoop.GroupV.SetThree.RowBelow.Numbers
public import QED.FourLoop.GroupV.SetThree.RowBelow.FunctionMatrix
public import QED.FourLoop.GroupV.Rows.StoredMatrix
public import QED.FourLoop.GroupV.SetThree.RowBelow.Leg00
public import QED.FourLoop.GroupV.SetThree.RowBelow.Leg01
public import QED.FourLoop.GroupV.SetThree.RowBelow.Leg02
public import QED.FourLoop.GroupV.SetThree.RowBelow.Leg03
public import QED.FourLoop.GroupV.SetThree.RowBelow.Leg04
public import QED.FourLoop.Passage.PathRowChange
public import QED.FourLoop.Passage.RowUpTo

/-!
# The row for `0 < t < 1`

`row` puts the legs together with the points between them and with the bounds of the errors, and
`functions` adds the matrix that expresses its functions by the functions of the path.
`checkedUpTo` says that the row satisfies all conditions on its legs and at the joints before `t =
1`.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.RowBelow

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

noncomputable section

/-- The stored row. -/
def row : Stored where
  cs := packedColumns
  legs := [[block0_0, block0_1], [block1_0], [block2_0], [block3_0], [block4_0, block4_1]]
  far := []
  offs := List.replicate 6 1
  pts := points
  bs := functionBounds
  as := farExponents
  eps := residualBounds
  del := pointErrors
  E := errorExponent
  Z := boundExponent

/-- The functions of the row, as combinations of the functions of the path. -/
def functions : RowFunctions (n := 358) := ⟨size, row, storedMatrix size 358 functionMatrix⟩

/-- **The system of the row.** -/
theorem row_sys : row.sys = system.all := cols_packedColumns

/-! ### The tests of the legs

One statement for each leg, with its number in the name: `finChecks0`, `finChecks1` and so on for
the residuals, `legTest0`, `legTest1` and so on for the place and the errors. -/

/-- The residual of the row on the leg 0. -/
theorem finChecks0 : Stored.FinChecks size row.cs (row.leg 0) :=
  finChecks_of_cols (Bs := [block0_0, block0_1]) cols_packedColumns sumTest_system (by
    intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl
    · exact check0_0
    · exact check0_1)

/-- The residual of the row on the leg 1. -/
theorem finChecks1 : Stored.FinChecks size row.cs (row.leg 1) :=
  finChecks_of_cols (Bs := [block1_0]) cols_packedColumns sumTest_system (by
    intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    subst hB
    exact check1_0)

/-- The residual of the row on the leg 2. -/
theorem finChecks2 : Stored.FinChecks size row.cs (row.leg 2) :=
  finChecks_of_cols (Bs := [block2_0]) cols_packedColumns sumTest_system (by
    intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    subst hB
    exact check2_0)

/-- The residual of the row on the leg 3. -/
theorem finChecks3 : Stored.FinChecks size row.cs (row.leg 3) :=
  finChecks_of_cols (Bs := [block3_0]) cols_packedColumns sumTest_system (by
    intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    subst hB
    exact check3_0)

/-- The residual of the row on the leg 4. -/
theorem finChecks4 : Stored.FinChecks size row.cs (row.leg 4) :=
  finChecks_of_cols (Bs := [block4_0, block4_1]) cols_packedColumns sumTest_system (by
    intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl
    · exact check4_0
    · exact check4_1)

/-- The points of the row increase, the last one is not less than `1`, and all legs have the offset
that the tests use. The list of points to be avoided is empty here, so the test says nothing about
singular points. -/
theorem endsTest_row : row.endsTest [] = true := by decide +kernel

/-- The entries of each column stand in increasing order. -/
theorem incrs_system : incrs system.all = true := by decide +kernel

/-- The place and the errors of the leg 0. -/
theorem legTest0 : row.legTest 0 = true := by decide +kernel

/-- The place and the errors of the leg 1. -/
theorem legTest1 : row.legTest 1 = true := by decide +kernel

/-- The place and the errors of the leg 2. -/
theorem legTest2 : row.legTest 2 = true := by decide +kernel

/-- The place and the errors of the leg 3. -/
theorem legTest3 : row.legTest 3 = true := by decide +kernel

/-- The place and the errors of the leg 4. -/
theorem legTest4 : row.legTest 4 = true := by decide +kernel

/-! ### The joints

One statement for each joint: `jointTests1` belongs to the point between the legs 0 and 1. -/

/-- The errors at the point between the legs 0 and 1. -/
theorem jointTests1 : row.jointTests size 1 340 differences1 = true := by decide +kernel

/-- The errors at the point between the legs 1 and 2. -/
theorem jointTests2 : row.jointTests size 2 340 differences2 = true := by decide +kernel

/-- The errors at the point between the legs 2 and 3. -/
theorem jointTests3 : row.jointTests size 3 340 differences3 = true := by decide +kernel

/-- The errors at the point between the legs 3 and 4. -/
theorem jointTests4 : row.jointTests size 4 340 differences4 = true := by decide +kernel

/-- Every leading coefficient is a polynomial that is not zero. -/
theorem lead_ne_zero : ((List.range size).map fun j => eqLead system.all j).all
    (fun p => p.any fun c => decide (c ≠ 0)) = true := by
  decide +kernel

/-- The row on its legs. -/
theorem legsUpTo : LegsUpTo (row.row size) (eqE row.sys) (eqM row.sys) 4 := by
  obtain ⟨bad, hb⟩ := exists_finite_zeros ((List.range size).map fun j => eqLead system.all j)
    fun p hp => by
      obtain ⟨c, h1, h2⟩ := List.any_eq_true.1 (List.all_eq_true.1 lead_ne_zero p hp)
      exact ⟨c, h1, of_decide_eq_true h2⟩
  refine legsUpTo_of_stored rfl endsTest_row (row_sys ▸ incrs_system) (bad := bad)
    (fun i y _ hy => ?_) (fun k hk => ?_) (fun k hk => ?_)
  · rw [row_sys]
    exact hb _ (List.mem_map.2 ⟨i, List.mem_range.2 i.2, rfl⟩) y hy
  · have hk : k < 5 := hk
    interval_cases k
    exacts [finChecks0, finChecks1, finChecks2, finChecks3, finChecks4]
  · have hk : k < 5 := hk
    interval_cases k
    exacts [legTest0, legTest1, legTest2, legTest3, legTest4]

/-- **The row on its legs and at its joints** before `t = 1`. -/
theorem checkedUpTo : CheckedUpTo (row.row size) (eqE row.sys) (eqM row.sys) 4 := by
  refine legsUpTo.checked fun k hk => ?_
  have hk : k < 4 := hk
  interval_cases k
  · exact jointUpTo_of_continuous legsUpTo (by decide)
      (joint1 : jointTest 1 row.cs 19 340 (row.pt (0 + 1)).1 (row.pt (0 + 1)).2 0
        (finEnds (row.leg 0) (row.leg (0 + 1))) differences1 = true) jointTests1
  · exact jointUpTo_of_continuous legsUpTo (by decide)
      (joint2 : jointTest 1 row.cs 19 340 (row.pt (1 + 1)).1 (row.pt (1 + 1)).2 0
        (finEnds (row.leg 1) (row.leg (1 + 1))) differences2 = true) jointTests2
  · exact jointUpTo_of_continuous legsUpTo (by decide)
      (joint3 : jointTest 1 row.cs 19 340 (row.pt (2 + 1)).1 (row.pt (2 + 1)).2 0
        (finEnds (row.leg 2) (row.leg (2 + 1))) differences3 = true) jointTests3
  · exact jointUpTo_of_continuous legsUpTo (by decide)
      (joint4 : jointTest 1 row.cs 19 340 (row.pt (3 + 1)).1 (row.pt (3 + 1)).2 0
        (finEnds (row.leg 3) (row.leg (3 + 1))) differences4 = true) jointTests4

end

end QED.FourLoop.GroupV.SetThree.RowBelow
