/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Rows.BoundTest
public import QED.FourLoop.GroupV.@@NS@@.PathBounds
public import QED.FourLoop.GroupV.@@NS@@.RowAbove.PathBounds
public import QED.FourLoop.GroupV.@@NS@@.RowBelow.PathBounds

/-!
# The stored bounds of the functions of the path of @@NAME@@

The tests of the two rows read the bounds of the functions of the path from two trees,
`RowBelow.pathBounds` and `RowAbove.pathBounds`. Here the kernel compares these trees with the
table `fnBnd` and with the powers `edgePow`, `numPow`, for which the bounds are proved
(`QED.FourLoop.GroupV.@@NS@@.PathBounds`). So the bounds hold with the numbers of the trees
(`boundedOnLeg_below`, `boundedOnLeg_above`, `boundedFrom_above`).
-/

@[expose] public section

namespace QED.FourLoop.GroupV.@@NS@@

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

/-- The entries of a tree are the bounds and the powers of the functions `l`, from the entry `i`
on. -/
private noncomputable def treeTest (L : ITree (ℕ × ℕ)) (pow : ℕ → ℕ) (l : List ℕ) : ℕ → Bool :=
  List.rec (fun _ => true) (fun a _ ih i => and
    (and (Nat.beq (L.get i).1 (fnBnd a)) (Nat.beq (L.get i).2 (pow a))) (ih (Nat.succ i))) l

/-- What the test says for one entry. -/
private theorem treeTest_sound {L : ITree (ℕ × ℕ)} {pow : ℕ → ℕ} : ∀ {l : List ℕ} {k : ℕ},
    treeTest L pow l k = true → ∀ i < l.length,
      L.get (k + i) = (fnBnd (l.getD i 0), pow (l.getD i 0)) := by
  intro l
  induction l with
  | nil => intro _ _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | cons a l ih =>
    intro k h i hi
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
    obtain ⟨h1, h3⟩ := (Bool.and_eq_true _ _).to_iff.1 h1
    cases i with
    | zero => exact Prod.ext (Nat.eq_of_beq_eq_true h1) (Nat.eq_of_beq_eq_true h3)
    | succ i =>
      rw [show k + (i + 1) = Nat.succ k + i by omega]
      exact ih h2 i (Nat.lt_of_succ_lt_succ hi)

/-- The list of the functions of the path has @@NF@@ members. -/
private theorem length_pathFunctionList : pathFunctionList.length = @@NF@@ := by decide +kernel

/-- The test of the tree of the row below one. -/
private theorem treeTest_below :
    treeTest RowBelow.pathBounds edgePow pathFunctionList 0 = true := by
  decide +kernel

/-- The test of the tree of the row above one. -/
private theorem treeTest_above : treeTest RowAbove.pathBounds numPow pathFunctionList 0 = true := by
  decide +kernel

/-- **The stored bounds for `0 < t < 1`**: the bound `fnBnd` and the power `edgePow`. -/
theorem pathBounds_below (i : Fin @@NF@@) :
    RowBelow.pathBounds.get i = (fnBnd (pathFunction i), edgePow (pathFunction i)) := by
  have h := treeTest_sound treeTest_below i (by
    rw [length_pathFunctionList]
    exact i.2)
  rwa [zero_add] at h

/-- **The stored bounds for `t > 1`**: the bound `fnBnd` and the power `numPow`. -/
theorem pathBounds_above (i : Fin @@NF@@) :
    RowAbove.pathBounds.get i = (fnBnd (pathFunction i), numPow (pathFunction i)) := by
  have h := treeTest_sound treeTest_above i (by
    rw [length_pathFunctionList]
    exact i.2)
  rwa [zero_add] at h

/-- **The bounds of the functions on a leg below one**, from the tree of the row. -/
theorem boundedOnLeg_below {a b : ℚ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    BoundedOnLeg pathValue (fun i => (RowBelow.pathBounds.get i).2)
      (fun i => (RowBelow.pathBounds.get i).1) a b := by
  simp only [pathBounds_below]
  exact boundedOnLeg_before_one ha hb

/-- **The bounds of the functions on a leg above one**, from the tree of the row; `b` is the right
end of the leg. -/
theorem boundedOnLeg_above {a b : ℚ} (ha : 1 ≤ a) :
    BoundedOnLeg pathValue (fun _ => 0) (fun i => RowAbove.pathBounds.boundAt b i) a b := by
  simp only [ITree.boundAt, pathBounds_above]
  exact boundedOnLeg_after_one ha

/-- **The bounds of the functions on the last leg**, from the tree of the row. -/
theorem boundedFrom_above {a : ℚ} (ha : 1 ≤ a) :
    BoundedFrom pathValue (fun i => (RowAbove.pathBounds.get i).2)
      (fun i => (RowAbove.pathBounds.get i).1) a := by
  simp only [pathBounds_above]
  exact boundedFrom_after_one ha

end QED.FourLoop.GroupV.@@NS@@
