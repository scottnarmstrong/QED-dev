/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.PathEquations
public import QED.FourLoop.GroupV.SetThree.RowBelow.ChangeTest0
public import QED.FourLoop.GroupV.SetThree.RowBelow.ChangeTest1
public import QED.FourLoop.GroupV.SetThree.RowBelow.ChangeTest2

/-!
# The change to the functions of the row for `0 < t < 1`

The functions of the row are combinations of the functions of the path, and the equations along the
path give the system of the row (`isChange_of_ne_zero`). The exceptional polynomials are the leading
polynomials of the equations along the path and the multipliers of the test. They are not zero, so
they have finitely many zeros. `QED.FourLoop.GroupV.SetThree.RowChange` chooses one finite set for
both rows.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.RowBelow

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

/-- All blocks of rows have a true test. -/
theorem blocks_test : ∀ b ∈ changeData.blocks,
    b.test system.tree.get pathSystem.all changeData.columns 354 358 = true := by
  intro b hb
  simp only [changeData, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact block0_test
  · exact block1_test
  · exact block2_test

/-- None of the exceptional polynomials is zero. -/
theorem exists_ne_zero_of_mem_exceptionalPolynomials :
    ∀ p ∈ changeData.exceptionalPolynomials pathSystem.all, ∃ c ∈ p, c ≠ 0 :=
  ChangeData.exists_ne_zero_of_mem_exceptionalPolynomials change_test blocks_test

/-- **The functions of the row solve the system of the row**, outside each finite set that contains
the zeros of the exceptional polynomials. -/
theorem isChange_of_ne_zero {r : RowFunctions (n := 358)} {bad : Finset ℝ} (hN : r.N = size)
    (hD : r.D.sys = system.all) (hS : r.S = storedMatrix r.N 358 functionMatrix)
    (hbad : ∀ p ∈ changeData.exceptionalPolynomials pathSystem.all, ∀ x : ℝ, x ∉ bad →
      evp p x ≠ 0) :
    r.IsChange (fun i t => (pathLead i).aeval t) (fun i j t => (pathCoefficient i j).aeval t)
      bad := by
  have h : r.N = 354 := hN
  simp only [aeval_pathLead, aeval_pathCoefficient]
  exact ChangeData.isChange hD hS (h ▸ system.tree_eq) (h ▸ functionMatrix.tree_eq)
    functionMatrix.columns.tree_eq denominators.columns_eq (h ▸ change_test) (h ▸ blocks_test) hbad

end QED.FourLoop.GroupV.SetThree.RowBelow
