/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowStored
import Mathlib.Data.List.GetD

/-!
# Lists of numbered entries

Rows and columns of sparse matrices are stored as lists of pairs, a number and an entry. The numbers
increase.

* `increasingTest`, `Increasing`: the numbers increase;
* `findEntry`: the entry with a given number; `sum_findEntry`: a sum over all numbers is a sum over
  the entries;
* `foldMatching`: one step for each pair of entries of two lists with the same number, found in one
  pass through both lists; `value_foldMatching`: the value of the result.

The definitions use the recursors, because the kernel evaluates them.
-/

open Finset
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

@[expose] public section

namespace QED.FourLoop.GroupV.Rows

noncomputable section

variable {α β β' γ : Type}

/-- The numbers of the list increase, from `n` on, and are smaller than `N`. -/
def increasingTest (N : ℕ) (r : List (ℕ × α)) : ℕ → Bool :=
  List.rec (fun _ => true) (fun p _ ih n => and (and (Nat.ble n p.1) (Nat.blt p.1 N))
    (ih (Nat.succ p.1))) r

/-- Different numbers. -/
theorem natBeq_eq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false :=
  Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')

/-- `F` is applied for each pair of entries of both lists with the same number. -/
def foldMatching (F : α → γ → β → β) (c : β) (L : List (ℕ × α)) : List (ℕ × γ) → β :=
  List.rec (fun _ => c) (fun p _ ih ent => List.rec c (fun e l ih' =>
    bif Nat.beq e.1 p.1 then F p.2 e.2 (ih l) else
      bif Nat.blt e.1 p.1 then ih' else ih (e :: l)) ent) L

/-- The entry with the number `i`. -/
def findEntry (i : ℕ) (l : List (ℕ × γ)) : Option γ :=
  List.rec none (fun p _ ih => bif Nat.beq p.1 i then some p.2 else ih) l

/-- The numbers of the list increase. -/
def Increasing (l : List (ℕ × γ)) : Prop := l.Pairwise fun a b => a.1 < b.1

/-- The entry with the number `i`, from the first member on. -/
theorem findEntry_cons (i : ℕ) (p : ℕ × γ) (l : List (ℕ × γ)) :
    findEntry i (p :: l) = bif Nat.beq p.1 i then some p.2 else findEntry i l := rfl

/-- All numbers are larger than `i`. -/
theorem findEntry_eq_none {i : ℕ} {l : List (ℕ × γ)} (h : ∀ p ∈ l, i < p.1) :
    findEntry i l = none := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    rw [findEntry_cons, natBeq_eq_false h1.ne']
    exact ih h2

/-- An entry that is found is a member of the list. -/
theorem mem_of_findEntry {i : ℕ} {l : List (ℕ × γ)} {g : γ} (h : findEntry i l = some g) :
    (i, g) ∈ l := by
  induction l with
  | nil => simp [findEntry] at h
  | cons p l ih =>
    rw [findEntry_cons] at h
    cases h1 : Nat.beq p.1 i
    · rw [h1, Bool.cond_false] at h
      exact List.mem_cons_of_mem _ (ih h)
    · rw [h1, Bool.cond_true, Option.some.injEq] at h
      rw [← Nat.eq_of_beq_eq_true h1, ← h]
      exact List.mem_cons_self

/-- A list with a true test increases, and its numbers are between `n` and `N`. -/
theorem increasing_of_test {N : ℕ} : ∀ {l : List (ℕ × γ)} {n : ℕ}, increasingTest N l n = true →
    Increasing l ∧ ∀ p ∈ l, n ≤ p.1 ∧ p.1 < N := by
  intro l
  induction l with
  | nil => intro n _; exact ⟨List.Pairwise.nil, by simp⟩
  | cons p l ih =>
    intro n h
    obtain ⟨h0, h1⟩ := (Bool.and_eq_true _ _).mp h
    obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp h0
    obtain ⟨h4, h5⟩ := ih h1
    have h2 := Nat.le_of_ble_eq_true h2
    have h3 : p.1 < N := Nat.blt_eq.mp h3
    exact ⟨List.pairwise_cons.2 ⟨fun q hq => (h5 q hq).1, h4⟩, List.forall_mem_cons.2
      ⟨⟨h2, h3⟩, fun q hq => ⟨by have := (h5 q hq).1; omega, (h5 q hq).2⟩⟩⟩

/-- The same for the entries of a stored column. -/
theorem increasing_of_incr :
    ∀ {l : List (ℕ × List (List ℤ))} {n : ℕ}, incr l n = true → Increasing l := by
  intro l
  induction l with
  | nil => intro n _; exact List.Pairwise.nil
  | cons p l ih =>
    intro n h
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).to_iff.1 h
    exact List.pairwise_cons.2 ⟨fun q hq => incr_le h2 q hq, ih h2⟩

/-- **The value of the products of two lists**, if `F` adds the value `v a g`. -/
theorem value_foldMatching {μ : β → ℝ} {F : α → γ → β → β} {v : α → γ → ℝ}
    (hF : ∀ a g c, μ (F a g c) = v a g + μ c) (c : β) :
    ∀ {L : List (ℕ × α)}, Increasing L →
      ∀ {ent : List (ℕ × γ)}, Increasing ent →
        μ (foldMatching F c L ent) = (L.map fun p => (findEntry p.1 ent).elim 0 (v p.2)).sum +
          μ c := by
  intro L
  induction L with
  | nil => intro _ ent _; simp [foldMatching]
  | cons p L ih =>
    intro hL ent
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hL
    induction ent with
    | nil =>
      intro _
      change μ c = _
      have h3 : ((p :: L).map fun p => (findEntry p.1 ([] : List (ℕ × γ))).elim 0 (v p.2)).sum =
          0 :=
        List.sum_eq_zero fun y hy => by
          obtain ⟨p, -, rfl⟩ := List.mem_map.1 hy
          rfl
      rw [h3, zero_add]
    | cons e l ih' =>
      intro he
      obtain ⟨h3, h4⟩ := List.pairwise_cons.1 he
      change μ (bif Nat.beq e.1 p.1 then F p.2 e.2 (foldMatching F c L l) else
        bif Nat.blt e.1 p.1 then foldMatching F c (p :: L) l else foldMatching F c L (e :: l)) = _
      have h5 (ha : e.1 ≤ p.1) : (L.map fun p => (findEntry p.1 (e :: l)).elim 0 (v p.2)).sum =
          (L.map fun p => (findEntry p.1 l).elim 0 (v p.2)).sum :=
        congrArg List.sum (List.map_congr_left fun p' hp => by
          have := h1 p' hp
          rw [findEntry_cons, natBeq_eq_false (by omega), Bool.cond_false])
      cases h6 : Nat.beq e.1 p.1
      · have h6 := Nat.ne_of_beq_eq_false h6
        rw [Bool.cond_false]
        cases h7 : Nat.blt e.1 p.1
        · have h7 : ¬ e.1 < p.1 := fun h => by
            rw [Nat.blt_eq.mpr h] at h7; exact Bool.noConfusion h7
          have h8 : findEntry p.1 (e :: l) = none := findEntry_eq_none (List.forall_mem_cons.2
            ⟨by omega, fun q hq => by have := h3 q hq; omega⟩)
          rw [Bool.cond_false, ih h2 he, List.map_cons, List.sum_cons, h8]
          simp
        · have h7 : e.1 < p.1 := Nat.blt_eq.mp h7
          rw [Bool.cond_true, ih' h4, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
            h5 h7.le, findEntry_cons, natBeq_eq_false h6, Bool.cond_false]
      · have h6' := Nat.eq_of_beq_eq_true h6
        rw [Bool.cond_true, hF, ih h2 h4, List.map_cons, List.sum_cons, h5 h6'.le, findEntry_cons,
          h6, Bool.cond_true, Option.elim_some, add_assoc]

/-- What holds step by step holds for all pairs. -/
theorem foldMatching_rel {R : β → β' → Prop} {F : α → γ → β → β} {F' : α → γ → β' → β'}
    (hF : ∀ a g k c, R k c → R (F a g k) (F' a g c)) {k : β} {c : β'} (h : R k c) :
    ∀ (L : List (ℕ × α)) (ent : List (ℕ × γ)),
      R (foldMatching F k L ent) (foldMatching F' c L ent) := by
  intro L
  induction L with
  | nil => exact fun _ => h
  | cons p L ih =>
    intro ent
    induction ent with
    | nil => exact h
    | cons e l ih' =>
      change R (bif Nat.beq e.1 p.1 then F p.2 e.2 (foldMatching F k L l) else
        bif Nat.blt e.1 p.1 then foldMatching F k (p :: L) l else foldMatching F k L (e :: l))
          (bif Nat.beq e.1 p.1 then F' p.2 e.2 (foldMatching F' c L l) else
            bif Nat.blt e.1 p.1 then foldMatching F' c (p :: L) l else foldMatching F' c L (e :: l))
      cases Nat.beq e.1 p.1
      · cases Nat.blt e.1 p.1
        · exact ih _
        · exact ih'
      · exact hF _ _ _ _ (ih _)

/-- A sum over all numbers below `N` is a sum over the entries. -/
theorem sum_findEntry {M : Type} [AddCommMonoid M] {N : ℕ} (v : ℕ → γ → M) :
    ∀ {l : List (ℕ × γ)}, Increasing l → (∀ p ∈ l, p.1 < N) →
    ∑ k : Fin N, (findEntry k l).elim 0 (v k) = (l.map fun p => v p.1 p.2).sum := by
  intro l
  induction l with
  | nil => intro _ _; simp [findEntry]
  | cons p l ih =>
    intro h hN
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    obtain ⟨h3, h4⟩ := List.forall_mem_cons.1 hN
    rw [List.map_cons, List.sum_cons, ← ih h2 h4]
    have key (k : Fin N) : (findEntry k (p :: l)).elim 0 (v k) =
        (if (⟨p.1, h3⟩ : Fin N) = k then v p.1 p.2 else 0) + (findEntry k l).elim 0 (v k) := by
      rw [findEntry_cons]
      split_ifs with h6
      · subst h6
        rw [Nat.beq_refl, Bool.cond_true, findEntry_eq_none h1]
        simp
      · rw [natBeq_eq_false fun h' => h6 (Fin.ext h'), Bool.cond_false, zero_add]
    rw [sum_congr rfl fun k _ => key k, sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ _)]

/-- A sum over the entries in which only the number `j` counts. -/
theorem sum_ite_eq_findEntry {M : Type} [AddCommMonoid M] (j : ℕ) (v : γ → M)
    {r : List (ℕ × γ)} (h : Increasing r) :
    (r.map fun e => if e.1 = j then v e.2 else 0).sum = (findEntry j r).elim 0 v := by
  induction r with
  | nil => rfl
  | cons e r ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    rw [List.map_cons, List.sum_cons, ih h2, findEntry_cons]
    split_ifs with h3
    · subst h3
      rw [Nat.beq_refl, Bool.cond_true, findEntry_eq_none h1]
      simp
    · rw [natBeq_eq_false h3, Bool.cond_false, zero_add]

/-- The entry of a stored column, from the first member on. -/
private theorem entL_cons (i : ℕ) (e : ℕ × List (List ℤ)) (l : List (ℕ × List (List ℤ))) :
    entL i (e :: l) = bif Nat.beq e.1 i then e.2.getD 0 [] else entL i l := rfl

/-- The first polynomial of the entry with the number `i` of a stored column. -/
theorem findEntry_entL (i : ℕ) (x y : ℝ) (l : List (ℕ × List (List ℤ))) :
    (findEntry i l).elim 0 (fun ps => evp (ps.getD 0 []) x * y) = evp (entL i l) x * y := by
  induction l with
  | nil => change (0 : ℝ) = evp [] x * y; simp
  | cons p l ih =>
    rw [findEntry_cons, entL_cons]
    cases Nat.beq p.1 i
    · exact ih
    · rfl

end

end QED.FourLoop.GroupV.Rows
