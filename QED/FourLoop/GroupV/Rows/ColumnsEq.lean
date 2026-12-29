/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowStored

/-!
# A test that two systems are equal

The value of the test is computed by reduction in the kernel.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Rows

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

/-- Two lists are equal, with the test `f` for the elements. -/
noncomputable def listTest {α : Type} (f : α → α → Bool) : List α → List α → Bool :=
  List.rec (fun l => List.rec true (fun _ _ _ => false) l)
    (fun a _ ih l => List.rec false (fun b l' _ => and (f a b) (ih l')) l)

/-- Lists with a true test are equal. -/
theorem eq_of_listTest {α : Type} {f : α → α → Bool} (h : ∀ a b, f a b = true → a = b) :
    ∀ {l l' : List α}, listTest f l l' = true → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h1 => by cases h1
  | _ :: _, [], h1 => by cases h1
  | a :: l, b :: l', h1 => by
    obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp (show and (f a b) (listTest f l l') = true from h1)
    rw [h a b h2, eq_of_listTest h h3]

/-- Two integers are equal. -/
noncomputable def intTest (a b : ℤ) : Bool :=
  Int.rec (fun m => Int.rec (fun n => Nat.beq m n) (fun _ => false) b)
    (fun m => Int.rec (fun _ => false) (fun n => Nat.beq m n) b) a

/-- Integers with a true test are equal. -/
theorem eq_of_intTest : ∀ a b, intTest a b = true → a = b
  | .ofNat _, .ofNat _, h => congrArg Int.ofNat (Nat.eq_of_beq_eq_true h)
  | .ofNat _, .negSucc _, h => by cases h
  | .negSucc _, .ofNat _, h => by cases h
  | .negSucc _, .negSucc _, h => congrArg Int.negSucc (Nat.eq_of_beq_eq_true h)

/-- Two entries of a column are equal. -/
noncomputable def entryTest (a b : ℕ × List (List ℤ)) : Bool :=
  and (Nat.beq a.1 b.1) (listTest (listTest intTest) a.2 b.2)

/-- Two columns are equal. -/
noncomputable def columnTest (a b : Col) : Bool :=
  and (listTest (listTest intTest) a.e b.e) (listTest entryTest a.ent b.ent)

/-- Columns with a true test are equal. -/
theorem eq_of_columnTest : ∀ a b, columnTest a b = true → a = b
  | ⟨e, l⟩, ⟨e', l'⟩, h => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    have h1 : e = e' := eq_of_listTest (fun _ _ => eq_of_listTest eq_of_intTest) h1
    have h2 : l = l' := eq_of_listTest (fun a b h3 => by
      obtain ⟨h4, h5⟩ := (Bool.and_eq_true _ _).mp h3
      exact Prod.ext (Nat.eq_of_beq_eq_true h4)
        (eq_of_listTest (fun _ _ => eq_of_listTest eq_of_intTest) h5)) h2
    rw [h1, h2]

/-- The packed columns `cs` are the columns `S`, one after the other. -/
noncomputable def columnsTest (K : ℕ) : List ℕ → List Col → Bool :=
  List.rec (fun S => List.rec true (fun _ _ _ => false) S)
    (fun x _ ih S => List.rec false
      (fun c S' _ => and (withCol K x fun c' => columnTest c' c) (ih S')) S)

/-- **The packed columns `cs` are the system `S`.** -/
theorem cols_eq_of_columnsTest {K : ℕ} :
    ∀ {cs : List ℕ} {S : List Col}, columnsTest K cs S = true → cols K cs = S
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: cs, c :: S, h => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp
      (show and (withCol K x fun c' => columnTest c' c) (columnsTest K cs S) = true from h)
    rw [withCol_eq] at h1
    exact congrArg₂ List.cons (eq_of_columnTest _ _ h1) (cols_eq_of_columnsTest h2)

/-- The columns from `a` on, from a test of the next `k` columns and the columns after them. -/
theorem cols_drop {K a k : ℕ} {cs : List ℕ} {S : List Col}
    (h₁ : columnsTest K ((cs.drop a).take k) ((S.drop a).take k) = true)
    (h₂ : cols K (cs.drop (a + k)) = S.drop (a + k)) : cols K (cs.drop a) = S.drop a := by
  rw [← List.take_append_drop k (cs.drop a), ← List.take_append_drop k (S.drop a), List.drop_drop,
    List.drop_drop, ← h₂, ← cols_eq_of_columnsTest h₁]
  exact List.map_append

/-- **The tests of the blocks of a leg** with the system `S` are tests with its packed columns. -/
theorem finChecks_of_cols {N m₁ m₂ : ℕ} {cs : List ℕ} {S : List Col} {Bs : List Block}
    (hc : cols 1 cs = S) (hS : sumTest S m₁ m₂ = true)
    (h : ∀ B ∈ Bs, B.finCheck N [] S m₁ m₂ = true) : Stored.FinChecks N cs Bs := by
  subst hc
  exact ⟨m₁, m₂, by rwa [withCols_eq], fun B hB => by rw [withCols_eq]; exact h B hB⟩

/-- **The tests of the blocks of the last leg** with the system `S` are tests with its packed
columns. -/
theorem farChecks_of_cols {N m₁ m₂ : ℕ} {cs : List ℕ} {S : List Col}
    {Bs : List ((Block × ℕ) × ℤ)} (hc : cols 1 cs = S) (hS : sumTest S m₁ m₂ = true)
    (h : ∀ B ∈ Bs, B.1.1.farCheck B.1.2 N [] S m₁ m₂ = true) : Stored.FarChecks N cs Bs := by
  subst hc
  exact ⟨m₁, m₂, by rwa [withCols_eq], fun B hB => by rw [withCols_eq]; exact h B hB⟩

end QED.FourLoop.GroupV.Rows
