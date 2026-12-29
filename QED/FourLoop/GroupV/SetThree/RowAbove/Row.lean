/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.RowAbove.Joints
public import QED.FourLoop.GroupV.SetThree.RowAbove.Numbers
public import QED.FourLoop.GroupV.SetThree.RowAbove.FunctionMatrix
public import QED.FourLoop.GroupV.Rows.StoredMatrix
public import QED.FourLoop.GroupV.SetThree.RowAbove.Leg00
public import QED.FourLoop.GroupV.SetThree.RowAbove.Leg01
public import QED.FourLoop.GroupV.SetThree.RowAbove.Leg02
public import QED.FourLoop.GroupV.SetThree.RowAbove.Leg03
public import QED.FourLoop.GroupV.SetThree.RowAbove.Leg04
public import QED.FourLoop.GroupV.SetThree.RowAbove.Leg05
public import QED.FourLoop.GroupV.SetThree.RowAbove.Leg06
public import QED.FourLoop.Passage.RowSingularPoints
public import QED.FourLoop.Passage.PathRowChange
public import QED.FourLoop.Passage.RowUpTo

/-!
# The row for `t > 1`

`row` puts the legs together with the points between them and with the bounds of the errors, and
`functions` adds the matrix that expresses its functions by the functions of the path.
`checkedOffFinite` says that the row satisfies all conditions on its legs and at its joints.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.RowAbove

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

noncomputable section

/-- The stored row. -/
def row : Stored where
  cs := packedColumns
  legs := [[block0_0, block0_1], [block1_0], [block2_0], [block3_0], [block4_0], [block5_0]]
  far := [((block6_0, 0), 0)]
  offs := List.replicate 7 1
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
  finChecks_of_cols (Bs := [block4_0]) cols_packedColumns sumTest_system (by
    intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    subst hB
    exact check4_0)

/-- The residual of the row on the leg 5. -/
theorem finChecks5 : Stored.FinChecks size row.cs (row.leg 5) :=
  finChecks_of_cols (Bs := [block5_0]) cols_packedColumns sumTest_system (by
    intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    subst hB
    exact check5_0)

/-- The residual of the row on the last leg. -/
theorem farChecks : Stored.FarChecks size row.cs row.far :=
  farChecks_of_cols (Bs := [((block6_0, 0), 0)]) cols_packedColumns sumTest_system (by
    intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    subst hB
    exact check6_0)

/-- The points of the row increase, the last leg begins at `1` or later, the point `1` is not inside
a leg, and all legs have the offset that the tests use. -/
theorem endsTest_row : row.endsTest [(1, 1)] = true := by decide +kernel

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

/-- The place and the errors of the leg 5. -/
theorem legTest5 : row.legTest 5 = true := by decide +kernel

/-- The place and the errors of the last leg. -/
theorem farTests : row.farTests size = true := by decide +kernel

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

/-- The errors at the point between the legs 4 and 5. -/
theorem jointTests5 : row.jointTests size 5 340 differences5 = true := by decide +kernel

/-- The errors at the point between the legs 5 and 6. -/
theorem jointTests6 : row.jointTests size 6 340 differences6 = true := by decide +kernel

/-- **All joints of the row.** -/
theorem jointOk : ∀ k < row.K, (row.row size).JointOk (eqE row.sys) (eqM row.sys) k := by
  have hm := Stored.ends_mono (N := size) endsTest_row
  intro k hk
  have hk : k < 6 := hk
  interval_cases k
  · exact Stored.joint_fin hm (by decide)
      (joint1 : jointTest 1 row.cs 13 340 (row.pt (0 + 1)).1 (row.pt (0 + 1)).2 0
        (finEnds (row.leg 0) (row.leg (0 + 1))) differences1 = true) jointTests1
  · exact Stored.joint_fin hm (by decide)
      (joint2 : jointTest 1 row.cs 13 340 (row.pt (1 + 1)).1 (row.pt (1 + 1)).2 0
        (finEnds (row.leg 1) (row.leg (1 + 1))) differences2 = true) jointTests2
  · exact Stored.joint_fin hm (by decide)
      (joint3 : jointTest 1 row.cs 13 340 (row.pt (2 + 1)).1 (row.pt (2 + 1)).2 0
        (finEnds (row.leg 2) (row.leg (2 + 1))) differences3 = true) jointTests3
  · exact Stored.joint_fin hm (by decide)
      (joint4 : jointTest 1 row.cs 13 340 (row.pt (3 + 1)).1 (row.pt (3 + 1)).2 0
        (finEnds (row.leg 3) (row.leg (3 + 1))) differences4 = true) jointTests4
  · exact Stored.joint_fin hm (by decide)
      (joint5 : jointTest 1 row.cs 13 340 (row.pt (4 + 1)).1 (row.pt (4 + 1)).2 0
        (finEnds (row.leg 4) (row.leg (4 + 1))) differences5 = true) jointTests5
  · exact Stored.joint_far rfl
      (joint6 : jointTest 1 row.cs 13 340 (row.pt (5 + 1)).1 (row.pt (5 + 1)).2 15
        (farEnds (row.leg 5) (row.far.map Prod.fst)) differences6 = true) jointTests6

/-- Every leading coefficient is a polynomial that is not zero. -/
theorem lead_ne_zero : ((List.range size).map fun j => eqLead system.all j).all
    (fun p => p.any fun c => decide (c ≠ 0)) = true := by
  decide +kernel

/-- **The row on its legs and at its joints.** -/
theorem checkedOffFinite : CheckedOffFinite (row.row size) (eqE row.sys) (eqM row.sys) := by
  obtain ⟨bad, hb⟩ := exists_finite_zeros ((List.range size).map fun j => eqLead system.all j)
    fun p hp => by
      obtain ⟨c, h1, h2⟩ := List.any_eq_true.1 (List.all_eq_true.1 lead_ne_zero p hp)
      exact ⟨c, h1, of_decide_eq_true h2⟩
  refine checkedOffFinite_of_stored endsTest_row (row_sys ▸ incrs_system) (bad := bad)
    (fun i y _ hy => ?_) (fun k hk => ?_) (fun k hk => ?_) farChecks farTests jointOk
  · rw [row_sys]
    exact hb _ (List.mem_map.2 ⟨i, List.mem_range.2 i.2, rfl⟩) y hy
  · have hk : k < 6 := hk
    interval_cases k
    exacts [finChecks0, finChecks1, finChecks2, finChecks3, finChecks4, finChecks5]
  · have hk : k < 6 := hk
    interval_cases k
    exacts [legTest0, legTest1, legTest2, legTest3, legTest4, legTest5]

end

end QED.FourLoop.GroupV.SetThree.RowAbove
