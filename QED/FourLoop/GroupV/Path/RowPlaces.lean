/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.ValueTree

/-!
# Inserted values from many sectors

A row takes the stored values of its labels from many sectors. They are leaves of a tree over the
stored labels of these sectors, and a list has the way to each of them.

* `HaveValues.of_ways`: the values at the ends of the ways are the values of the labels.
* `entries_of_one`: a list as the entries of one list, in their order.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path

open QED.Algebra.RatCert.Replay

variable {F : ℕ → Factor} {t : ℕ → Template} {m : ℕ → MomentumChange} {q : ℕ → ZeroSector}

/-- The values at the ends of the ways `I` in a tree are the values of the labels if this is so for
all leaves of the tree. -/
theorem HaveValues.of_ways {T : ValueTree} (hT : HaveValues F t m q (T.entries [])) {I : List ℕ}
    {Y : List (ℕ × StoredValue)} (hI : Y = I.map T.get) : HaveValues F t m q Y := fun f hf x hx => by
  rw [hI] at hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact hT f hf _ (T.get_mem i)

/-- The entries of a list are the entries of the only list in `[Y]`, in their order. -/
theorem entries_of_one {α : Type*} (Y : List α) :
    Y.map some = ((List.range Y.length).map (Prod.mk 0)).map
      fun i => (([Y] : List (List α))[i.1]?.getD [])[i.2]? := by
  refine List.ext_getElem? fun n => ?_
  by_cases h : n < Y.length
  · simp [h]
  · simp [h]

end QED.FourLoop.GroupV.Path

end
