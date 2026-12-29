/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Rows.StoredMatrix

/-!
# The entries of a stored matrix that are not zero

An entry that is not zero comes from a stored entry. So a statement about all entries that are not
zero follows from a test of the stored rows.
-/

@[expose] public section

open Polynomial

namespace QED.FourLoop.GroupV.Rows

variable {l : MatrixRows}

/-- An entry whose constant term is not zero is stored, with a constant term that is not zero. -/
theorem exists_mem_of_constEntry_ne_zero {j i : ℕ} (h : constEntry l j i ≠ 0) :
    ∃ e ∈ l.getD j [], e.1 = i ∧ e.2.2.getD 0 0 ≠ 0 := by
  by_contra h1
  push Not at h1
  refine h (List.sum_eq_zero fun x hx => ?_)
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  split_ifs with h2
  · rw [h1 e he h2, Int.cast_zero, zero_div]
  · rfl

/-- An entry that is not zero is stored. -/
theorem exists_mem_of_storedMatrix_ne_zero {N n : ℕ} {j : Fin N} {i : Fin n}
    (h : storedMatrix N n l j i ≠ 0) : ∃ e ∈ l.getD j [], e.1 = i := by
  by_contra h1
  push Not at h1
  refine h ?_
  rw [storedMatrix, Matrix.of_apply]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  rw [ite_eq_right (h1 e he)]

end QED.FourLoop.GroupV.Rows
