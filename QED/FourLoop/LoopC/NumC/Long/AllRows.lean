/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.SystemPart
public import QED.FourLoop.LoopC.NumC.Long.OldRows

/-!
# All equations of the row from the longer system

Most equations of the row are also equations of the longer system. The others follow from it through
the relations of the functions.

* `LongRows`: the equations of the longer system;
* `rows_of_long`: **the equations of all functions of the row** from `LongRows` and the condition
  `PointZero`.
-/

@[expose] public section

namespace QED.FourLoop.LoopC.NumC.Long

open QED.FourLoop.LoopB QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

/-- The functions whose equations differ in the two systems. -/
def otherRows : List ℕ := oldForms.map Prod.fst

/-- The equation of the function `i` of the row holds at `d = 4`, outside `bad`. -/
def RowHolds (bad : Finset ℝ) (i : Fin NumC.N) : Prop :=
  (rowForm (NumC.N + i) (Row.eqLead i) (Row.eqCoef i)).Vanishes bad
    (extVal (fun j => one (NumC.label j)) NumC.N)

/-- The equations of the longer system hold. -/
def LongRows (bad : Finset ℝ) : Prop :=
  ∀ i : Fin N, (rowForm (N + i) (eqLead i) (eqCoef i)).Vanishes bad
    (extVal (fun j => one (label j)) N)

theorem same_ok :
    withCols 1 cs (fun S => withCols 1 Row.cs (samePart NumC.N otherRows 0 S)) = true := by
  decide +kernel

theorem rowCs_length : Row.cs.length = NumC.N := by
  decide +kernel

/-- The equations `newForms` belong to functions of the longer system. -/
theorem newForms_mem : (newForms.all fun q => Nat.blt q.1 N) = true := by
  decide +kernel

/-- **The equations of all functions of the row.** -/
theorem rows_of_long {bad : Finset ℝ} (hb : Stored.badSet badList ⊆ bad)
    (h : LongRows bad) (hx : PointZero) (i : Fin NumC.N) : RowHolds bad i := by
  by_cases h2 : (oldForms.any fun q => Nat.beq q.1 i) = true
  · exact old_vanish hb (fun q hq =>
      h ⟨q.1, Nat.le_of_ble_eq_true (List.all_eq_true.1 newForms_mem q hq)⟩) hx i h2
  have h3 : keepRow NumC.N otherRows i = true := by
    rw [Bool.not_eq_true] at h2
    rw [keepRow, otherRows, List.any_map]
    have h4 : (oldForms.any ((fun k => Nat.beq k i) ∘ Prod.fst)) = false := h2
    rw [h4]
    exact (Bool.and_eq_true _ _).mpr ⟨Nat.ble_eq_true_of_le i.2, rfl⟩
  have h4 := same_ok
  rw [withCols_eq, withCols_eq] at h4
  exact samePart_vanishes h4 (by rw [cols, List.length_map, rowCs_length]) le_N
    (fun j => congrArg one (label_castLE j)) h3 (h (i.castLE le_N))

end QED.FourLoop.LoopC.NumC.Long

end
