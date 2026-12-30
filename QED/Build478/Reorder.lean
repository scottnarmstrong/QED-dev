/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.FormC.Records

/-!
# Balanced lookup for checked permutations of full terms and pairs
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.Trace

/-- Leaves are short lists in their original order. Branch lengths are derived. -/
inductive Index (α : Type) where
  | leaf (xs : List α)
  | join (l r : Index α)

namespace Index

variable {α : Type}

def flat : Index α → List α
  | leaf xs => xs
  | join l r => l.flat ++ r.flat

def count : Index α → ℕ
  | leaf xs => xs.length
  | join l r => Nat.add l.count r.count

def atPos : Index α → ℕ → Option α
  | leaf xs, i => xs[i]?
  | join l r, i =>
    bif Nat.blt i l.count then l.atPos i else r.atPos (Nat.sub i l.count)

theorem length (t : Index α) : t.flat.length = t.count := by
  induction t <;> simp [flat, count, *, Nat.add_eq]

theorem position (t : Index α) (i : ℕ) : t.atPos i = t.flat[i]? := by
  induction t generalizing i with
  | leaf xs => rfl
  | join l r hl hr =>
    rw [flat, atPos]
    by_cases h : i < l.flat.length
    · rw [List.getElem?_append_left h, ← length, show Nat.blt i l.flat.length = true from
        Nat.blt_eq.mpr h]
      exact hl i
    · rw [List.getElem?_append_right (by omega), ← length,
        show Nat.blt i l.flat.length = false by
          exact Bool.eq_false_iff.mpr (fun q => h (Nat.blt_eq.mp q))]
      exact hr _

theorem reorder (xs ys : List α) (t : Index α) (p : List ℕ)
    (src : t.flat = xs) (occ : positions t.count p = true)
    (dst : p.map t.atPos = ys.map some) : xs.Perm ys := by
  subst xs
  apply order_sound (p := p)
  · rwa [length]
  · simpa only [funext (position t)] using dst

end Index

def pairPerm (xs ys : List Pair) := xs.Perm ys
def termPerm (xs ys : List Term) := xs.Perm ys

theorem leftEq {α : Type} (a : List α) : a = a := rfl

theorem rightEq {α : Type} (a : List α) : a.map some = a.map some := rfl

theorem unchanged {α : Type} (a : List α) : a.Perm a := List.Perm.refl _

end QED.FourLoop.GroupV.Path.FormC.Trace

end
