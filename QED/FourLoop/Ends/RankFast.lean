/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Ends.PowerCheck

/-!
# A faster check of a table of ranks

The masks of the bases and the numbers of bits are taken from tables.
-/

@[expose] public section

open Finset

namespace QED.FourLoop.Ends

noncomputable section

/-- The faster check: `ms` are the masks of some bases and `C` is a table of the numbers of bits. -/
def rankFast (N : ℕ) (ms : List ℕ) (C R : ℕ) : Bool :=
  (List.range (2 ^ N)).all fun T => ms.any fun b => Nat.ble (nib R T) (nib C (Nat.land T b))

/-- The table of the numbers of bits is right. -/
def popcOk (N C : ℕ) : Bool := (List.range (2 ^ N)).all fun T => Nat.beq (nib C T) (popc N T)

/-- The faster check gives the check with the bases themselves. -/
theorem rankOk_of_fast {N C R : ℕ} {bs : List (List ℕ)} {ms : List ℕ} (hC : popcOk N C = true)
    (hm : (ms.all fun x => (bs.map maskOf).contains x) = true)
    (h : rankFast N ms C R = true) : rankOk N bs R = true := by
  refine List.all_eq_true.2 fun T hT => ?_
  obtain ⟨b, hb, h1⟩ := List.any_eq_true.1 (List.all_eq_true.1 h T hT)
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.contains_iff_mem.1 (List.all_eq_true.1 hm b hb))
  have h2 : T.land (maskOf l) < 2 ^ N := lt_of_le_of_lt Nat.and_le_left (List.mem_range.1 hT)
  refine List.any_eq_true.2 ⟨l, hl, ?_⟩
  rw [← Nat.eq_of_beq_eq_true (List.all_eq_true.1 hC _ (List.mem_range.2 h2))]
  exact h1

end

end QED.FourLoop.Ends

end
