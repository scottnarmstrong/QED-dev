/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.MeanFun
public import QED.Algebra.RatCert.ReplayBox
public import QED.Algebra.RatCert.StoredFun

/-!
# The columns of stored values are in a list

A stored value is a sum of functions. Each function belongs to a column, a usual integral, and the
last 64 bits of its entry are the packed label of this integral. `columnsIn K V` says that the
column of each function of `V` is in the list `K`. For the kernel this is a search in a binary tree
that is made from `K`, with few steps for each function if `K` is increasing. `columns_mem` proves
that an accepted value has only columns in `K`; for this the order of `K` does not matter.
`allColumnsIn` is the same test for some values of a table one after the other.
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay

open QED.Algebra.CompactCert (rec_eq)

noncomputable section

/-- A binary tree with the entries of a list: the entry in the middle, the tree of the entries
before it and the tree of the entries after it. The depth `n` is enough for less than `2 ^ n`
entries. -/
def searchTree : ℕ → List ℕ → LookupTree ℕ :=
  Nat.rec (fun _ => .nil) fun _ ih l =>
    List.rec .nil (fun a r _ => .node a (ih (l.take (l.length / 2))) (ih r))
      (l.drop (l.length / 2))

/-- The search for `x` in a tree with smaller entries on the left and larger entries on the right.
-/
def inSearchTree (x : ℕ) (T : LookupTree ℕ) : Bool :=
  LookupTree.rec false (fun a _ _ hl hr =>
    cif Nat.beq x a then true else cif Nat.ble x a then hl else hr) T

/-- **The column of each function of the stored value `V` is in the list `K`.** The list should be
increasing, with less than 1024 entries. -/
def columnsIn (K : List ℕ) (V : StoredValue) : Bool :=
  StoredValue.rec (fun n _ x => Nat.rec true (fun a s => lazyAnd (inSearchTree
    (Nat.mod (columnAndPowers x a) (twoPow (nat_lit 64))) (searchTree 10 K)) s) n) V

/-- The test for the `n` stored values `v a, …, v (a + n - 1)`. -/
def allColumnsIn (K : List ℕ) (v : ℕ → StoredValue) (a n : ℕ) : Bool :=
  Nat.rec true (fun i s => lazyAnd (columnsIn K (v (Nat.add a i))) s) n

/-- What the search finds in the tree is in the list. -/
private theorem mem_of_inSearchTree {x : ℕ} :
    ∀ {n : ℕ} {l : List ℕ}, inSearchTree x (searchTree n l) = true → x ∈ l
  | 0, _, h => Bool.noConfusion h
  | n + 1, l, h => by
    change inSearchTree x (List.rec .nil (fun a r _ => .node a (searchTree n (l.take
      (l.length / 2))) (searchTree n r)) (l.drop (l.length / 2))) = true at h
    rcases h1 : l.drop (l.length / 2) with _ | ⟨a, r⟩
    · rw [h1] at h
      exact Bool.noConfusion h
    · rw [h1] at h
      have h2 : ∀ y ∈ a :: r, y ∈ l := fun y hy => List.mem_of_mem_drop (h1 ▸ hy)
      change (cif Nat.beq x a then true else cif Nat.ble x a then
        inSearchTree x (searchTree n (l.take (l.length / 2)))
        else inSearchTree x (searchTree n r)) = true at h
      simp only [rec_eq] at h
      split_ifs at h with h3 h4
      · exact h2 x (Nat.eq_of_beq_eq_true h3 ▸ List.mem_cons_self)
      · exact List.mem_of_mem_take (mem_of_inSearchTree h)
      · exact h2 x (List.mem_cons_of_mem _ (mem_of_inSearchTree h))

/-- **An accepted stored value has only columns of the list.** -/
theorem columns_mem {K : List ℕ} {V : StoredValue} (h : columnsIn K V = true) :
    ∀ a < V.n, columnAndPowers V.x a % 2 ^ 64 ∈ K := by
  obtain ⟨n, B, x⟩ := V
  have h2 : twoPow (nat_lit 64) = 2 ^ 64 := by simp [twoPow]
  change ∀ a < n, columnAndPowers x a % 2 ^ 64 ∈ K
  induction n with
  | zero => exact fun a ha => absurd ha a.not_lt_zero
  | succ n ih =>
    have h1 : lazyAnd (inSearchTree (columnAndPowers x n % twoPow (nat_lit 64)) (searchTree 10 K))
        (columnsIn K ⟨n, B, x⟩) = true := h
    rw [lazyAnd_eq, Bool.and_eq_true, h2] at h1
    intro a ha
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h3 | rfl
    exacts [ih h1.2 a h3, mem_of_inSearchTree h1.1]

/-- Each of the tested values is accepted. -/
theorem columnsIn_of_all {K : List ℕ} {v : ℕ → StoredValue} {a : ℕ} :
    ∀ {n : ℕ}, allColumnsIn K v a n = true → ∀ i, a ≤ i → i < a + n → columnsIn K (v i) = true
  | 0, _, i, h1, h2 => absurd h2 (by omega)
  | n + 1, h, i, h1, h2 => by
    have h3 : lazyAnd (columnsIn K (v (a + n))) (allColumnsIn K v a n) = true := h
    rw [lazyAnd_eq, Bool.and_eq_true] at h3
    rcases Nat.lt_or_ge i (a + n) with h4 | h4
    · exact columnsIn_of_all h3.2 i h1 h4
    · exact (show i = a + n by omega) ▸ h3.1

end

end QED.Algebra.RatCert.Replay

end
