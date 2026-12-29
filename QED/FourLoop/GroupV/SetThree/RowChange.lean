/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.RowBelow.Change
public import QED.FourLoop.GroupV.SetThree.RowAbove.Change

/-!
# The functions of both rows solve the systems of the rows

The functions of the rows for `0 < t < 1` and for `t > 1` are combinations of the 358 functions of
the path. `RowBelow.isChange` and `RowAbove.isChange` prove that they solve the stored systems of
the rows, if the functions of the path solve the equations along the path. The proofs divide by
polynomials in `t`. `exceptionalPoints` is a finite set that contains the zeros of these polynomials
for both rows; it also contains the positive zeros of the leading polynomials of the equations along
the path (`aeval_pathLead_ne_zero`).
-/

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree

/-- The exceptional polynomials of both rows. -/
noncomputable def exceptionalPolynomials : List (List ℤ) :=
  RowBelow.changeData.exceptionalPolynomials pathSystem.all ++
    RowAbove.changeData.exceptionalPolynomials pathSystem.all

/-- The zeros of the exceptional polynomials are contained in a finite set. -/
theorem exists_exceptionalPoints :
    ∃ bad : Finset ℝ, ∀ p ∈ exceptionalPolynomials, ∀ x : ℝ, x ∉ bad → evp p x ≠ 0 :=
  exists_finite_zeros _ fun p hp => (List.mem_append.1 hp).elim
    (RowBelow.exists_ne_zero_of_mem_exceptionalPolynomials p)
    (RowAbove.exists_ne_zero_of_mem_exceptionalPolynomials p)

/-- **The exceptional points of both rows**: a finite set that contains the zeros of the exceptional
polynomials. -/
noncomputable def exceptionalPoints : Finset ℝ := exists_exceptionalPoints.choose

/-- Outside the exceptional points no exceptional polynomial is zero. -/
theorem evp_ne_zero_of_notMem_exceptionalPoints {p : List ℤ} (hp : p ∈ exceptionalPolynomials)
    {x : ℝ} (hx : x ∉ exceptionalPoints) : evp p x ≠ 0 :=
  exists_exceptionalPoints.choose_spec p hp x hx

/-- **The leading polynomials of the equations along the path** are not zero outside the exceptional
points. -/
theorem aeval_pathLead_ne_zero (i : Fin 358) (t : ℝ) (_ : 0 < t) (ht : t ∉ exceptionalPoints) :
    (pathLead i).aeval t ≠ 0 := by
  rw [aeval_pathLead]
  refine evp_ne_zero_of_notMem_exceptionalPoints
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨_, ?_, rfl⟩))) ht
  rw [pathSystem_getD, ← pathSystem.tree_eq]
  exact List.mem_map_of_mem (List.mem_range.2 i.2)

/-- **The functions of the row for `0 < t < 1` solve the system of the row.** -/
theorem RowBelow.isChange {r : RowFunctions (n := 358)} (hN : r.N = size)
    (hD : r.D.sys = system.all) (hS : r.S = storedMatrix r.N 358 functionMatrix) :
    r.IsChange (fun i t => (pathLead i).aeval t) (fun i j t => (pathCoefficient i j).aeval t)
      exceptionalPoints :=
  isChange_of_ne_zero hN hD hS fun _ hp _ hx =>
    evp_ne_zero_of_notMem_exceptionalPoints (List.mem_append_left _ hp) hx

/-- **The functions of the row for `t > 1` solve the system of the row.** -/
theorem RowAbove.isChange {r : RowFunctions (n := 358)} (hN : r.N = size)
    (hD : r.D.sys = system.all) (hS : r.S = storedMatrix r.N 358 functionMatrix) :
    r.IsChange (fun i t => (pathLead i).aeval t) (fun i j t => (pathCoefficient i j).aeval t)
      exceptionalPoints :=
  isChange_of_ne_zero hN hD hS fun _ hp _ hx =>
    evp_ne_zero_of_notMem_exceptionalPoints (List.mem_append_right _ hp) hx

end QED.FourLoop.GroupV.SetThree
