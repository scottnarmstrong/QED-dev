/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.@@NS@@.ValueBounds

/-!
# The weights of the values at `t = 0` in the value of @@NAME@@

The leading coefficient of @@NAME@@ is a sum of the final integrals with coefficients
(`finalLeadingCoefficient`). Written for the functions of the path at `t = 0`, the function `i` has
the coefficient `targetWeight i`, a sum over the entries of `finalTable`.
-/

open Finset

@[expose] public section

namespace QED.FourLoop.GroupV.@@NS@@

/-- The sum of the leading coefficients of the entries that belong to the function `i` of the
path. -/
def entryWeight (i : ℕ) (l : List (ℕ × ℕ × ℕ × List ℤ)) : ℚ :=
  List.rec 0 (fun e _ s => bif Nat.beq e.2.1 i then (e.2.2.2.getD 0 0 : ℚ) / e.2.2.1 + s else s) l

/-- The coefficient of the function `i` of the path in the sum of the final integrals, from the
first @@final@@ entries of the table. -/
def targetWeight (i : ℕ) : ℚ := entryWeight i (finalTable.take @@final@@)

/-- The first @@final@@ entries of the table. -/
private theorem map_finalEntry : (List.range @@final@@).map finalEntry = finalTable.take @@final@@ := by
  decide +kernel

/-- The final integrals belong to functions of the path. -/
private theorem finalEntry_lt : ∀ k < @@final@@, (finalEntry k).2.1 < @@NF@@ := by decide +kernel

/-- **The coefficients of the functions of the path**, as sums over the final integrals. -/
theorem sum_finalLeadingCoefficient (i : Fin @@NF@@) :
    ∑ k ∈ range @@final@@ with finalPathIndex k = i, finalLeadingCoefficient k = targetWeight i := by
  have h (l : List (ℕ × ℕ × ℕ × List ℤ)) : entryWeight i l =
      (l.map fun e => if e.2.1 = (i : ℕ) then (e.2.2.2.getD 0 0 : ℚ) / e.2.2.1 else 0).sum := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      rw [List.map_cons, List.sum_cons, ← ih]
      change (bif Nat.beq e.2.1 i then _ + entryWeight i l else entryWeight i l) = _
      split_ifs with h
      · rw [h, Nat.beq_refl, Bool.cond_true]
      · rw [zero_add, show Nat.beq e.2.1 i = false from
          Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h'), Bool.cond_false]
  rw [targetWeight, h, ← map_finalEntry, List.map_map, sum_filter,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine sum_congr rfl fun k hk => ?_
  have h1 : finalPathIndex k = i ↔ (finalEntry k).2.1 = (i : ℕ) := by
    rw [Fin.ext_iff, finalPathIndex, Fin.val_ofNat,
      Nat.mod_eq_of_lt (finalEntry_lt k (mem_range.1 hk))]
  simp only [Function.comp_apply, h1, finalLeadingCoefficient, finalCoefficient, le_refl, ite_true,
    Int.toNat_zero]

end QED.FourLoop.GroupV.@@NS@@
