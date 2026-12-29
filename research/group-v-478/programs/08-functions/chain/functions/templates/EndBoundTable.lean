/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

@@imports@@public import @@NS@@.EndBoundShift

/-!
# Explicit bounds of the functions of @@NAME@@

* `fnBnd`: the table of the bounds, `0` for the functions without a bound;
* `fnBnd_spec`: **the bound of the function `i`** for all `t > 0`.
-/

@[expose] public section

namespace @@NS@@

/-- The bounds of @@WSHIFT@@ with shifted families. -/
def bndTabS : List (ℕ × ℕ) := [@@shifted@@]

/-- All rows. -/
def bndRows : List (List (ℕ × ℕ)) := [
@@lists@@, bndTabS]

/-- The bounds of the functions with a numerator from shifted families. -/
theorem bndShift_ok : ∀ r ∈ bndTabS, FnBnd r.1 r.2 := by
  simp only [bndTabS, List.forall_mem_cons]
  exact ⟨@@shiftedproofs@@⟩

/-- Every row is a bound. -/
theorem bndRows_ok : ∀ l ∈ bndRows, ∀ r ∈ l, FnBnd r.1 r.2 := by
  simp only [bndRows, List.forall_mem_cons]
  exact ⟨
@@proofs@@⟩

@@if manyfunctions@@
/-- The bounds of the rows as one number, with 64 bits for each function. -/
def boundPacked : ℕ :=
  @@packed@@

/-- **The bound of the function `i`**; `0` if there is none. -/
def fnBnd (i : ℕ) : ℕ := Nat.land (Nat.shiftRight boundPacked (64 * i)) 0xffffffffffffffff

/-- The number has the bounds of the rows. -/
theorem bndRows_eq : (bndRows.all fun l => l.all fun r => Nat.beq r.2 (fnBnd r.1)) = true := by
  decide +kernel

/-- Every function with a bound has a row. -/
theorem bndRows_all : Ends.covered @@NF@@ (fun i => !Nat.beq (fnBnd i) 0)
    (bndRows.flatMap fun l => l.map Prod.fst) = true := by
  decide +kernel

/-- **The bounds of the functions** for all `t > 0`. -/
theorem fnBnd_spec {i : ℕ} (hi : i < @@NF@@) (h : fnBnd i ≠ 0) : FnBnd i (fnBnd i) := by
  have h0 : Nat.beq (fnBnd i) 0 = false :=
    Bool.eq_false_iff.2 fun h0 => h (Nat.eq_of_beq_eq_true h0)
  have h1 := Ends.mem_of_covered bndRows_all hi (congrArg not h0)
  obtain ⟨l, hl, h2⟩ := List.mem_flatMap.1 h1
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h2
  have h3 := List.all_eq_true.1 (List.all_eq_true.1 bndRows_eq l hl) r hr
  exact Nat.eq_of_beq_eq_true h3 ▸ bndRows_ok l hl r hr

@@else@@
/-- **The bound of the function `i`**; `0` if there is none. -/
def fnBnd (i : ℕ) : ℕ := [
@@table@@].getD i 0

/-- Every entry of the table has a row. -/
theorem bndRows_all : (List.range @@NF@@).all (fun i => Nat.beq (fnBnd i) 0 ||
    bndRows.any fun l => l.any fun r => Nat.beq r.1 i && Nat.beq r.2 (fnBnd i)) = true := by
  decide +kernel

/-- **The bounds of the functions** for all `t > 0`. -/
theorem fnBnd_spec {i : ℕ} (hi : i < @@NF@@) (h : fnBnd i ≠ 0) : FnBnd i (fnBnd i) := by
  have h1 := List.all_eq_true.1 bndRows_all i (List.mem_range.2 hi)
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq, h, false_or] at h1
  obtain ⟨l, hl, r, hr, rfl, h2⟩ := h1
  exact h2 ▸ bndRows_ok l hl r hr

@@fi@@
end @@NS@@
