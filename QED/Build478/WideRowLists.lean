/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.Reorder

/-! # Join checked indices for separately declared row input slices -/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC.Trace

/-- The index flattens to the supplied upper row slice. -/
def rowInputFlat (index : Index Term) (slice : List Term) : Prop :=
  index.flat = slice

/-- Flattening the joined indices appends the two input slices in order. -/
theorem joinedRowIndex (l r : Index Term) (xs ys : List Term)
    (hl : l.flat = xs) (hr : r.flat = ys) :
    (Index.join l r).flat = xs ++ ys := by
  simp only [Index.flat, hl, hr]

end QED.FourLoop.GroupV.Path.FormC.Trace

end
