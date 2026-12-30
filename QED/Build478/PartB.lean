/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.BatchTest

/-!
# Dividing a part into consecutive pieces

Both sides of the division use the same cut in the same list.
-/

@[expose] public section
namespace QED.FourLoop.GroupV.Path.FastB

open QED.Algebra.RatCert.Replay

/-- Every member of an accepted part passes the test, and conversely. -/
theorem part_iff {α : Type} (f : α → Bool) (xs : List α) :
    partTest f xs = true ↔ ∀ x ∈ xs, f x = true := by
  induction xs with
  | nil => simp [partTest]
  | cons x xs ih =>
    change lazyAnd (f x) (partTest f xs) = true ↔ _
    cases hx : f x with
    | false => simp [lazyAnd, hx]
    | true => simp [lazyAnd, hx, ih]

/-- Checking the prefix and suffix checks the original part. -/
theorem cut {α : Type} {f : α → Bool} {xs : List α} (n : Nat)
    (h : partTest f (xs.take n) = true) (k : partTest f (xs.drop n) = true) :
    partTest f xs = true := by
  rw [part_iff] at h k ⊢
  intro x hx
  have h' : x ∈ xs.take n ++ xs.drop n := by rw [List.take_append_drop]; exact hx
  exact (List.mem_append.mp h').elim (h x) (k x)

/-- A test can be replaced on each entry by one implied by it. -/
theorem transfer {α : Type} {f k : α → Bool} (step : ∀ x, f x = true → k x = true)
    {xs : List (List α)} (h : every f xs = true) : every k xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change lazyAnd (partTest f x) (every f xs) = true at h
    cases hp : partTest f x with
    | false => rw [hp] at h; contradiction
    | true =>
      rw [hp] at h
      refine more ?_ (ih h)
      exact (part_iff k x).2 fun y hy => step y ((part_iff f x).1 hp y hy)

end QED.FourLoop.GroupV.Path.FastB
end
