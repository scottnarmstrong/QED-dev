/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.NextCancellation

/-!
# The weight of a table as one number

The sum of all coefficients of a 24-order table, as a function of the tree of its records that the
kernel computes together with the sums at the labels. Both need the terms of all segments, so in one
theorem the kernel computes them once.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Relations.Next

open Finset

/-- The sum of the coefficients of the segments with the numbers from `g` on, one for each entry of
the list `l`. -/
noncomputable def weightFrom (d : Dat) (l : List Sg) : ℕ → ℕ :=
  List.rec (fun _ => nat_lit 0)
    (fun _ _ ih g => Nat.add (wsum d.st (cells d g)) (ih (Nat.succ g))) l

/-- One step of `chunkWeight`: the segment number `g`, if the list has one more entry, and `r` for
the rest of the list. -/
noncomputable def weightStep (d : Dat) (g : ℕ) (r : List Sg → ℕ) (l : List Sg) : ℕ :=
  List.rec (nat_lit 0) (fun _ t _ => Nat.add (wsum d.st (cells d g)) (r t)) l

/-- The sum of the coefficients of a chunk. The numbers of the first eight segments are written as
numerals, as in the rows, so that the kernel finds the terms of these segments again. -/
noncomputable def chunkWeight (d : Dat) : ℕ :=
  weightStep d (nat_lit 0) (weightStep d (nat_lit 1) (weightStep d (nat_lit 2)
    (weightStep d (nat_lit 3) (weightStep d (nat_lit 4) (weightStep d (nat_lit 5)
      (weightStep d (nat_lit 6) (weightStep d (nat_lit 7) fun l =>
        weightFrom d l (nat_lit 8)))))))) d.s

/-- The sum of the coefficients of all chunks of a tree with `j` levels. -/
noncomputable def treeWeight (t : Tr) : ℕ → ℕ :=
  Tr.rec (motive := fun _ => ℕ → ℕ) (fun _ => nat_lit 0)
    (fun d j => Nat.rec (chunkWeight d) (fun _ _ => nat_lit 0) j)
    (fun _ _ hl hr j => Nat.rec (nat_lit 0) (fun i _ => Nat.add (hl i) (hr i)) j) t

private theorem weightFrom_eq (d : Dat) (l : List Sg) (g : ℕ) :
    weightFrom d l g = ∑ i ∈ range l.length, wsum d.st (cells d (g + i)) := by
  induction l generalizing g with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, sum_range_succ', Nat.add_comm]
    refine (congrArg (wsum d.st (cells d g) + ·) (ih (g + 1))).trans ?_
    refine congrArg (wsum d.st (cells d g) + ·) (sum_congr rfl fun i _ => ?_)
    rw [Nat.add_assoc, Nat.add_comm 1]

private theorem chunkWeight_eq (d : Dat) (h : d.st ≤ 1024) : chunkWeight d = lw d := by
  have e : ∀ (g : ℕ) (r : List Sg → ℕ), (∀ l, r l = weightFrom d l (g + 1)) →
      ∀ l, weightStep d g r l = weightFrom d l g := fun g r hr l => by
    cases l with
    | nil => rfl
    | cons a l => exact congrArg (wsum d.st (cells d g) + ·) (hr l)
  have e0 : chunkWeight d = weightFrom d d.s 0 :=
    e 0 _ (e 1 _ (e 2 _ (e 3 _ (e 4 _ (e 5 _ (e 6 _ (e 7 _ fun _ => rfl))))))) d.s
  rw [e0, weightFrom_eq, lw]
  refine sum_congr rfl fun g _ => ?_
  rw [Nat.zero_add, wsum_eq _ _ h]

private theorem treeWeight_eq (t : Tr) (j : ℕ) (h : AG j t) : treeWeight t j = tw j t := by
  induction t generalizing j with
  | nil => exact (tw_nil j).2.symm
  | lf d =>
    cases j with
    | zero => exact chunkWeight_eq d h.1
    | succ j => exact ((congrArg₂ (· + ·) (tw_nil j).2 (tw_nil j).2 : _ = 0 + 0)).symm
  | nd l r hl hr =>
    cases j with
    | zero => exact (tw_nil 0).2.symm
    | succ j => exact congrArg₂ (· + ·) (hl j h.1) (hr j h.2)

/-- The empty tree is good. -/
theorem ag_nil (j : ℕ) : AG j .nil := (tw_nil j).1

/-- A record of the table is good. -/
theorem ag_lf {T : Tr} {c : ℕ} {d : Dat} (h : Tie T c d) : AG (nat_lit 0) (.lf d) := h.2

/-- A node is good if its two parts are. -/
theorem ag_nd (j : ℕ) (l r : Tr) (hl : AG j l) (hr : AG j r) : AG (Nat.succ j) (.nd l r) := ⟨hl, hr⟩

/-- **The certificate of a table**: all labels are done with the sum `s` of the coefficients, `s` is
the weight of the whole table, and its records are good. -/
theorem right_of_weight (T : Tr) (F s : ℕ)
    (h : Ch T F s ∧ Nat.beq (treeWeight T (nat_lit 13)) s = true) (g : AG (nat_lit 13) T) :
    Right T :=
  right h.1 ⟨g, (treeWeight_eq T 13 g).symm.trans (Nat.eq_of_beq_eq_true h.2)⟩

end QED.FourLoop.GroupV.Relations.Next
