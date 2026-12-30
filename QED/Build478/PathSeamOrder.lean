/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QED.Build478.Combine

/-! # Use a checked index order to rearrange a list of terms -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.PathSeam

open Trace.FastC (lookup order)

noncomputable section

/-- Rearrange terms by the supplied indices. -/
def orderedTerms (xs : List Term) (indices : List Nat) : List Term :=
  indices.filterMap (lookup xs)

/-- Checked indices use every term exactly once. -/
theorem orderTerms (xs : List Term) (indices : List Nat)
    (perm : positions xs.length indices = true)
    (covered : (indices.map (lookup xs)).all Option.isSome = true) :
    xs.Perm (orderedTerms xs indices) := by
  apply order xs _ indices perm
  clear perm
  induction indices with
  | nil => rfl
  | cons i is ih =>
    have h := Bool.and_eq_true_iff.mp covered
    cases eq : lookup xs i with
    | none => simp [eq] at h
    | some t =>
      simp only [orderedTerms, List.map_cons, List.filterMap_cons, eq]
      exact congrArg (some t :: ·) (ih h.2)

end

end QED.FourLoop.GroupV.Path.FormC.PathSeam

end
