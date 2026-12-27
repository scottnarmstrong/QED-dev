/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Disc.Down
public import QED.FourLoop.SetThree.Num.Disc.Point38
public import QED.FourLoop.SetThree.Num.Disc.Point4
public import QED.FourLoop.SetThree.Num.Disc.Point40
public import QED.FourLoop.SetThree.Num.Disc.Up
public import QED.FourLoop.SetThree.Num.LinearSystem
public import QED.FourLoop.SetThree.Num.NumbersFinal
import Mathlib.Tactic.NormNum

/-!
# Group III, decimals: the stored numbers of the closed system

`numData` puts the stored numbers of all parts together. `numData_up`, `numData_down`,
`numData_conditions` and `numData_system` are the hypotheses of `NumData.quadrature` for these
numbers, except the comparison `Links` with the rows at the singular points.

The equations of the linear system are, in this order: the relation of the point `16`, the two
relations of the point `1`, the three start values, the row at infinity, `13` conditions at `T = 40`,
`5` conditions at `T = 3 / 8`, and the known coefficient `25`. The condition `c = 3`, `j = 5` at
`T = 40` and the condition `c = 0`, `j = 0` at `T = 3 / 8` are true, but they are not used.
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num

open Final

/-- **The stored numbers.** -/
def numData : NumData where
  base59 := base59
  path59 := path59
  base16 := base16
  path16 := path16
  base63 := base63
  path63 := path63
  disc63 := disc63
  base31 := base31
  path31 := path31
  base1 := base1
  path1 := path1
  disc1 := disc1
  errUp4 := errUp4
  errUp := errUp
  errDown := errDown
  end4 := end4
  end9 := end9
  end13 := end13
  end40 := end40
  end38 := end38
  row16 := row16
  row1a := row1a
  row1b := row1b
  row1 := row1
  row3 := row3
  row6 := row6
  rowFar := rowFar
  rowsInf := [(0, 0, rowInf0_0), (1, 0, rowInf1_0), (1, 1, rowInf1_1), (1, 2, rowInf1_2),
    (2, 0, rowInf2_0), (2, 1, rowInf2_1), (2, 2, rowInf2_2), (2, 3, rowInf2_3), (2, 4, rowInf2_4),
    (3, 1, rowInf3_1), (3, 2, rowInf3_2), (3, 3, rowInf3_3), (3, 4, rowInf3_4), (3, 5, rowInf3_5)]
  rowsZero := [(0, 0, rowZero0_0), (1, 0, rowZero1_0), (1, 1, rowZero1_1), (2, 0, rowZero2_0),
    (2, 1, rowZero2_1), (2, 2, rowZero2_2)]
  rowLast := rowLast
  l16 := 2 ^ 40
  l1 := 2 ^ 40
  lInf := 2 ^ 40
  lZero := 2 ^ 40
  σ := 350
  sys := sysData
  pick := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26,
    27, 0]
  g := 270
  y := formRow
  β₀ := 18224345516
  e := formErr

/-- **The columns on the path upwards.** -/
theorem numData_up : numData.Up := fun _ _ h h4 h59 h16 h63 r0 => up h h4 h59 h16 h63 r0

/-- **The columns on the path downwards.** -/
theorem numData_down : numData.Down := fun _ _ h h4 h31 h1 r0 r1 => down h h4 h31 h1 r0 r1

/-- **The tests of the equations.** -/
theorem numData_conditions : numData.Conditions where
  passed4 := end4_passed
  row1 := row1_test
  row3 := row3_test
  row6 := row6_test
  rowFar := rowFar_test
  passed40 := end40_passed
  rowsInf r hr := by
    simp only [numData, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rowInf0_0_test
    · exact rowInf1_0_test
    · exact rowInf1_1_test
    · exact rowInf1_2_test
    · exact rowInf2_0_test
    · exact rowInf2_1_test
    · exact rowInf2_2_test
    · exact rowInf2_3_test
    · exact rowInf2_4_test
    · exact rowInf3_1_test
    · exact rowInf3_2_test
    · exact rowInf3_3_test
    · exact rowInf3_4_test
    · exact rowInf3_5_test
  rowLast := rowLast_test
  passed38 := end38_passed
  rowsZero r hr := by
    simp only [numData, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rowZero0_0_test
    · exact rowZero1_0_test
    · exact rowZero1_1_test
    · exact rowZero2_0_test
    · exact rowZero2_1_test
    · exact rowZero2_2_test

/-- **The integral of the closed system**, with `52` decimals. -/
def numValue : ℚ := 14176872207118167212896498494741339359777867083841036 / 10 ^ 52

theorem numData_eqs : allN 26 numData.pickTest = true := by decide +kernel

/-- **The tests of the linear system**, with `50` decimals of the result. -/
theorem numData_system : numData.System numValue (1 / 10 ^ 50) where
  size := rfl
  eqs := fun k hk => allN_get numData_eqs k hk
  bound := sysData_bound
  last := by decide +kernel
  form := by decide +kernel
  result := by decide +kernel

/-- A result that is wrong in the decimal `50` does not have the test. -/
theorem not_numData_system : ¬ numData.System (numValue + 2 / 10 ^ 50) (1 / 10 ^ 50) := fun h =>
  absurd h.result (by decide +kernel)

end QED.FourLoop.SetThree.Num
end
