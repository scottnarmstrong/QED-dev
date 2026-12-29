/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.RowProducts
public import QED.Algebra.RatCert.MeanFun
public import QED.Algebra.RatCert.NumberLanes

/-!
# The test of the products of a row in two parts, and a test for many rows

For the largest rows the test `checkProducts` needs much memory. It can be done for some groups of
columns first and then for the others. The short tests are done for many rows in one theorem. A
function of the values of a look-up tree is a look-up in a tree of the same form.
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay

/-- The groups of `l` and then the groups of `l'`. -/
def ColumnGroupList.append (l l' : ColumnGroupList) : ColumnGroupList := match l with
  | .z => l'
  | .c G l => .c G (l.append l')

/-- The residues of the rows come first, for each test of them. -/
private theorem rowResidues_and (Fs : ℕ → Factor) (B nz F n1 : ℕ) (R : ProductRow)
    (f g : RowResidues → Bool) : rowResidues Fs B nz F n1 R (fun l => lazyAnd (f l) (g l)) =
      lazyAnd (rowResidues Fs B nz F n1 R f) (rowResidues Fs B nz F n1 R g) := by
  obtain ⟨⟨N, D, v⟩, K, E, T, C, m⟩ := R
  simp only [rowResidues, evalFirst_eq]
  generalize RowResidues.z = l
  induction N generalizing l with
  | zero => rfl
  | succ p ih => exact ih _

/-- **The test of a row in two parts.** -/
theorem checkProducts_append {Fs : ℕ → Factor} {l l' : ColumnGroupList} {B nz s : ℕ}
    {R : ProductRow} {L : RowLimit} (h : checkProducts Fs l B nz s R L = true)
    (h' : checkProducts Fs l' B nz s R L = true) :
    checkProducts Fs (l.append l') B nz s R L = true := by
  obtain ⟨V, K, E, T, C, m⟩ := R
  simp only [checkProducts, evalFirst_eq] at h h' ⊢
  have key : ∀ r : RowResidues, (ColumnGroupList.rec true (fun G _ t =>
      lazyAnd (checkGroup Fs G B nz (Nat.mul B nz) m r L) t) (l.append l') : Bool) =
      lazyAnd (ColumnGroupList.rec true (fun G _ t =>
        lazyAnd (checkGroup Fs G B nz (Nat.mul B nz) m r L) t) l)
      (ColumnGroupList.rec true (fun G _ t =>
        lazyAnd (checkGroup Fs G B nz (Nat.mul B nz) m r L) t) l') := by
    intro r
    clear h h'
    induction l with
    | z => rfl
    | c G l ih =>
      rw [lazyAnd_eq] at ih ⊢
      change lazyAnd _ _ = (lazyAnd _ _ && _)
      rw [lazyAnd_eq, lazyAnd_eq, Bool.and_assoc]
      exact congrArg _ ih
  simp only [key]
  rw [rowResidues_and, h, h']
  rfl

/-- The test `p` for the `n` numbers `a, …, a + n - 1`. -/
noncomputable def checkFrom (p : Nat → Bool) (a n : Nat) : Bool :=
  Nat.rec true (fun k t => lazyAnd t (evalFirst (Nat.add a k) p)) n

/-- What `checkFrom` tests. -/
theorem of_checkFrom {p : ℕ → Bool} {a n : ℕ} (h : checkFrom p a n = true) (i : ℕ) (h1 : a ≤ i)
    (h2 : i < a + n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkFrom, lazyAnd_eq, evalFirst_eq, Bool.and_eq_true] at h ih
    rcases Nat.lt_or_ge i (a + n) with h3 | h3
    · exact ih h.1 h3
    · obtain rfl : i = a + n := by omega
      exact h.2

/-- The same tree with the values `f v`. -/
noncomputable def LookupTree.map {α β : Type} (f : α → β) (T : LookupTree α) : LookupTree β :=
  LookupTree.rec .nil (fun v _ _ l r => .node (f v) l r) T

theorem LookupTree.get_map {α β : Type} (f : α → β) (d : α) (T : LookupTree α) (i : ℕ) :
    f (T.get d i) = (T.map f).get (f d) i := by
  induction T generalizing i with
  | nil => rfl
  | node v l r hl hr =>
    change f (cif Nat.beq i 0 then v else cif Nat.beq (Nat.mod (Nat.pred i) 2) 0 then
      l.get d (Nat.div (Nat.pred i) 2) else r.get d (Nat.div (Nat.pred i) 2)) =
        cif Nat.beq i 0 then f v else cif Nat.beq (Nat.mod (Nat.pred i) 2) 0 then
          (l.map f).get (f d) (Nat.div (Nat.pred i) 2) else
            (r.map f).get (f d) (Nat.div (Nat.pred i) 2)
    rw [← hl, ← hr]
    cases Nat.beq i 0 <;> cases Nat.beq (Nat.mod (Nat.pred i) 2) 0 <;> rfl

end QED.Algebra.RatCert.Replay

end
