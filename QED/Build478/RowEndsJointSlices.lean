/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Rows.JointTest

/-! # Joining tests on consecutive columns of the joint -/

@[expose] public section
namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows
open QED.Quadrature.ComplexPanel (bindN_eq)
noncomputable section

/-- The checked joint columns on adjacent ranges give the check over their union. -/
theorem jointColumns_append {D : JointNumbers} {U : ITree (ℕ × ℕ)}
    {S T : List Col} {A B : MatrixRows} {a : ℕ}
    (h : D.columnsTest U S A B a = true)
    (h' : D.columnsTest U T (A.drop S.length) (B.drop S.length) (a+S.length) = true) :
    D.columnsTest U (S ++ T) A B a = true := by
  induction S generalizing a A B with
  | nil => exact h'
  | cons c S ih =>
    cases A with
    | nil => simp [JointNumbers.columnsTest] at h
    | cons x A =>
      cases B with
      | nil => simp [JointNumbers.columnsTest] at h
      | cons y B =>
        change (D.columnTest U a c x y && D.columnsTest U S A B (a+1)) = true at h
        obtain ⟨hc, hs⟩ := (Bool.and_eq_true _ _).mp h
        change D.columnsTest U T (A.drop S.length) (B.drop S.length) (a+(S.length+1)) = true at h'
        have ht : D.columnsTest U T (A.drop S.length) (B.drop S.length) ((a+1)+S.length) = true := by
          rw [Nat.add_right_comm, Nat.add_assoc]
          exact h'
        change (D.columnTest U a c x y && D.columnsTest U (S ++ T) A B (a+1)) = true
        exact (Bool.and_eq_true _ _).mpr ⟨hc, ih hs ht⟩

/-- Join two consecutive tests given the same packed solution tree. -/
theorem jointPacked_join {D : JointNumbers} {S : List Col} {A B : MatrixRows}
    {a n m : ℕ} (hb : a+n ≤ S.length)
    (h : withPacked D.B D.Y (fun U => D.columnsTest U ((S.drop a).take n)
      (A.drop a) (B.drop a) a) = true)
    (h' : withPacked D.B D.Y (fun U => D.columnsTest U ((S.drop (a+n)).take m)
      (A.drop (a+n)) (B.drop (a+n)) (a+n)) = true) :
    withPacked D.B D.Y (fun U => D.columnsTest U ((S.drop a).take (n+m))
      (A.drop a) (B.drop a) a) = true := by
  rw [withPacked_eq] at h h' ⊢
  have hn : ((S.drop a).take n).length = n := by
    apply List.length_take_of_le
    rw [List.length_drop]
    omega
  rw [List.take_add, List.drop_drop]
  apply jointColumns_append h
  rw [hn, List.drop_drop, List.drop_drop]
  exact h'

end
end QED.FourLoop.GroupV.LegsGraded.Feed478
