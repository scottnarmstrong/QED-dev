/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Labels

/-!
# Further functions

The equations of the functions of the row are derived with some further functions, which do not
occur in the row itself.

* `N`, `label`: the functions of the row, and after them the further functions;
* `label_castLE`: the first functions are those of the row;
* `seeds_ok`, `conv_ok`: **the labels are accepted by the reduction and converge at `d = 4`**.
-/

@[expose] public section

namespace QED.FourLoop.LoopC.NumC.Long

open QED.FourLoop.LoopB QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Families

noncomputable section

/-- The number of functions. -/
def N : ℕ := 223

/-- The labels of the further functions. -/
def new : List ℕ := [
  0x166676877876776, 0x66667778776776, 0x166676977776776, 0x166676887776776, 0x166676787786776,
  0x166676877786776, 0x566686778767677, 0x566686787767677, 0x566686777776677, 0x566668777776677,
  0x566696777776677, 0x566696776867677, 0x566686777777577]

/-- The labels of all functions, first those of the row. -/
def labels : List ℕ := NumC.labels ++ new

/-- The label of the function `i`. -/
def label (i : Fin N) : ℕ := nth labels i

theorem le_N : NumC.N ≤ N := by decide

theorem labels_length : labels.length = N := by
  decide +kernel

/-- **The first functions are those of the row.** -/
theorem label_castLE (i : Fin NumC.N) : label (i.castLE le_N) = NumC.label i := by
  have h : ∀ i : Fin NumC.N, Nat.beq (label (i.castLE le_N)) (NumC.label i) = true := by
    decide +kernel
  exact Nat.eq_of_beq_eq_true (h i)

theorem new_ok : labelsOk convLab new = true := by
  decide +kernel

theorem labels_ok : labelsOk (fun κ => convSet.has κ || convLab κ) labels = true := by
  rw [labelsOk, labels, List.all_append, Bool.and_eq_true]
  refine ⟨List.all_eq_true.2 fun κ h => ?_, List.all_eq_true.2 fun κ h => ?_⟩
  · have h1 := List.all_eq_true.1 NumC.labels_ok κ h
    rw [Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, by rw [h1.2, Bool.true_or]⟩
  · have h1 := List.all_eq_true.1 new_ok κ h
    rw [Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, by rw [h1.2, Bool.or_true]⟩

theorem conv_of (κ : ℕ) (h : (convSet.has κ || convLab κ) = true) : convLab κ = true :=
  (Bool.or_eq_true _ _ ▸ h).elim (convSet_all.convLab κ) id

theorem seeds_ok (i : Fin N) : seedsOk (one (label i)) = true :=
  (labelsOk_nth conv_of labels_ok (i.2.trans_eq labels_length.symm)).1

theorem conv_ok (i : Fin N) : convLab (label i) = true :=
  (labelsOk_nth conv_of labels_ok (i.2.trans_eq labels_length.symm)).2

end

end QED.FourLoop.LoopC.NumC.Long

end
