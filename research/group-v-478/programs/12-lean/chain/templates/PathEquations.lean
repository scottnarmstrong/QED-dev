/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.@@NS@@.PathSystem
public import QED.FourLoop.Passage.RowDeriv

/-!
# The equations along the path of @@NAME@@

The functions `G i` of the path, `i` counted from zero in the order of `pathFunctionList`, satisfy
`pathLead i * dG i/dt = ∑ j, pathCoefficient i j * G j` with `t = 1 - z`. Here the polynomials are
defined from the stored columns `pathSystem.all`.

* `aeval_pathLead`, `aeval_pathCoefficient`: the values, in the form of the rows;
* `pathLead_eq`, `pathCoefficient_eq`, `pathCoefficient_eq_zero`: the polynomials from one stored
  column.
-/

open Polynomial
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

@[expose] public section

namespace QED.FourLoop.GroupV.@@NS@@

noncomputable section

/-- The factor of the derivative in the equation of the function `i`. -/
def pathLead (i : Fin @@NF@@) : ℤ[X] := polL (eqLead pathSystem.all i)

/-- The coefficient of the function `j` in the equation of the function `i`. -/
def pathCoefficient (i j : Fin @@NF@@) : ℤ[X] := polL (eqCoef pathSystem.all i j)

/-- The value of `pathLead`. -/
theorem aeval_pathLead (i : Fin @@NF@@) (t : ℝ) :
    (pathLead i).aeval t = evp (eqLead pathSystem.all i) t := aeval_polL t _

/-- The value of `pathCoefficient`. -/
theorem aeval_pathCoefficient (i j : Fin @@NF@@) (t : ℝ) :
    (pathCoefficient i j).aeval t = evp (eqCoef pathSystem.all i j) t := aeval_polL t _

/-- The numbers of the rows increase in each stored column. -/
theorem incrs_pathSystem : incrs pathSystem.all = true := by decide +kernel

/-- The member `i` of the list of the columns is the entry `i` of the tree. -/
theorem pathSystem_getD (i : Fin @@NF@@) :
    pathSystem.all.getD i default = pathSystem.tree.get i := by
  rw [← pathSystem.tree_eq]
  simp [List.getD, i.2]

/-- `pathLead i` stands in the column `i`. -/
theorem pathLead_eq (i : Fin @@NF@@) : pathLead i = polL ((pathSystem.tree.get i).e.getD 0 []) := by
  rw [pathLead, eqLead, pathSystem_getD]

/-- If the numbers increase, each entry of a column is found by its number. -/
private theorem entL_of_mem {l : List (ℕ × List (List ℤ))} {i : ℕ} {p : List (List ℤ)} :
    ∀ {n : ℕ}, incr l n = true → (i, p) ∈ l → entL i l = p.getD 0 [] := by
  induction l with
  | nil => intro _ _ h; simp at h
  | cons q l ih =>
    intro n h1 h
    obtain ⟨-, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h1
    change (bif Nat.beq q.1 i then q.2.getD 0 [] else entL i l) = _
    rcases List.mem_cons.1 h with rfl | h
    · rw [Nat.beq_refl, Bool.cond_true]
    · have h3 : q.1 + 1 ≤ i := incr_le h2 _ h
      have h4 : Nat.beq q.1 i = false :=
        Bool.eq_false_iff.2 fun h4 => by have := Nat.eq_of_beq_eq_true h4; omega
      rw [h4, Bool.cond_false]
      exact ih h2 h

/-- `pathCoefficient i j` stands in the column `j`, in the entry with the number `i`. -/
theorem pathCoefficient_eq {i j : Fin @@NF@@} {p : List (List ℤ)}
    (h : ((i : ℕ), p) ∈ (pathSystem.tree.get j).ent) :
    pathCoefficient i j = polL (p.getD 0 []) := by
  have h1 : incr (pathSystem.tree.get j).ent 0 = true := by
    refine incrs_sound incrs_pathSystem _ ?_
    rw [← pathSystem.tree_eq]
    exact List.mem_map_of_mem (List.mem_range.2 j.2)
  rw [pathCoefficient, eqCoef, pathSystem_getD, entL_of_mem h1 h]

/-- A function without an entry in the column `j` has the coefficient zero. -/
theorem pathCoefficient_eq_zero {i j : Fin @@NF@@}
    (h : ∀ p ∈ (pathSystem.tree.get j).ent, p.1 ≠ i) : pathCoefficient i j = 0 := by
  rw [pathCoefficient, eqCoef, pathSystem_getD]
  generalize (pathSystem.tree.get j).ent = l at h
  induction l with
  | nil => rfl
  | cons q l ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    change polL (bif Nat.beq q.1 i then q.2.getD 0 [] else entL i l) = 0
    have h3 : Nat.beq q.1 i = false := Bool.eq_false_iff.2 fun h3 => h1 (Nat.eq_of_beq_eq_true h3)
    rw [h3, Bool.cond_false]
    exact ih h2

end

end QED.FourLoop.GroupV.@@NS@@
