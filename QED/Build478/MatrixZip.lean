/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.MatrixReadParts

/-! # Read a row and the ordered tips of its multiplication tree together -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.FastMatrix

noncomputable section

def RowTarget.zipInputs (a : RowTarget) (t : Tree) : List Input :=
  List.zipWith (fun j p => ⟨j.num a.den 4,p.2.1,p.2.2⟩) a.jets (tips t)

/-- Test each signed tip once in the order of the row. -/
def RowTarget.ZipOK (a : RowTarget) (t : Tree) (g : Grid) (b : Bound) : Prop :=
  FastMatrix.Accepted g b (a.zipInputs t)

/-- Test a bounded part of the row in the same order. -/
def RowTarget.ZipPart (a : RowTarget) (t : Tree) (g : Grid) (b : Bound)
    (lo count : Nat) : Prop :=
  FastMatrix.Accepted g b (((a.zipInputs t).drop lo).take count)

theorem joinZipped {a : RowTarget} {t : Tree} {g : Grid} {b : Bound} {lo n m : Nat}
    (x : a.ZipPart t g b lo n) (y : a.ZipPart t g b (lo+n) m) :
    a.ZipPart t g b lo (n+m) := by
  unfold RowTarget.ZipPart Accepted at *
  rw [List.take_add, List.drop_drop, checkInputs_append, x, y]
  rfl

private theorem zipWith_same {α β γ : Type} (l : List α)
    (f : α → β → γ) (g : α → β) :
    List.zipWith f l (l.map g) = l.map (fun j => f j (g j)) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.zipWith_cons_cons, ih]

/-- The row order check makes the simultaneous reading usable by every product. -/
theorem acceptZipped (a : RowTarget) (index : Nat → Nat) (t : Tree) (g : Grid) (b : Bound)
    (ha : a.Aligned index t) (h : a.ZipOK t g b) : a.Accepted index t g b := by
  unfold RowTarget.ZipOK RowTarget.zipInputs at h
  rw [aligned_layout ha, zipWith_same] at h
  exact h

theorem completeZipped {a : RowTarget} {index : Nat → Nat} {t : Tree} {g : Grid}
    {b : Bound} {n : Nat} (ha : a.Aligned index t) (hn : a.jets.length = n)
    (h : a.ZipPart t g b 0 n) : a.Accepted index t g b := by
  apply acceptZipped a index t g b ha
  have he : (a.zipInputs t).length = a.jets.length := by
    unfold RowTarget.zipInputs
    rw [aligned_layout ha, zipWith_same, List.length_map]
  have hs : n = (a.zipInputs t).length := hn.symm.trans he.symm
  simpa only [RowTarget.ZipOK, RowTarget.ZipPart, List.drop_zero, hs, List.take_length] using h

end

end QED.FourLoop.GroupV.Path.FormC.FastMatrix

end
