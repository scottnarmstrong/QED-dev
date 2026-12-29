/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

@@imports@@
/-!
@@head@@-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace @@NS@@

@@tables@@/-- The rows of the constant functions: the shift, and the row for the mass shell. -/
def constRows : List (List ℤ × ℕ × Lab × Flat) := [
@@constants@@]

/-- All rows of this list pass their check. -/
theorem constRows_ok : (constRows.all fun r => constRow r.1 r.2) = true := by decide +kernel

/-- Each function with the mark `fnCst` has a row. -/
theorem constRows_all : (List.range @@NF@@).all (fun i => !(fnCst i) ||
    constRows.any fun r => Nat.beq r.2.1 i) = true := by
  decide +kernel

/-- **The @@WCONST@@.** -/
theorem fnL_const {i : ℕ} (hi : i < @@NF@@) (hc : fnCst i = true) {t : ℝ} (ht : 0 ≤ t) :
    fnL i t = fnL i 0 := by
  have h := List.all_eq_true.1 constRows_all i (List.mem_range.2 hi)
  simp only [hc, Bool.not_true, Bool.false_or, List.any_eq_true] at h
  obtain ⟨r, hr, h1⟩ := h
  exact Nat.eq_of_beq_eq_true h1 ▸ const_of_row (List.all_eq_true.1 constRows_ok r hr) ht

@@if manyfunctions@@
/-- The numbers of all functions with a row for infinity. -/
def farIndices : List ℕ :=
@@indices@@

/-- Each function has a row for infinity, or it is constant. -/
theorem farIndices_all : covered @@NF@@ (fun i => !fnCst i) farIndices = true := by decide +kernel

/-- Each function with a row has its rate at infinity. -/
theorem farFn_of_mem : ∀ i ∈ farIndices, HasLim i → FarFn i := by
  simp only [farIndices, List.forall_mem_append, List.forall_mem_map, List.forall_mem_singleton]
  exact ⟨
@@proofs@@⟩

/-- **The functions at infinity.** -/
theorem farFn {i : ℕ} (hi : i < @@NF@@) (hc : fnCst i = false) (hl : HasLim i) : FarFn i :=
  farFn_of_mem i (mem_of_covered farIndices_all hi (by rw [hc, Bool.not_false])) hl

@@else@@
/-- Each function has a row for infinity, or it is constant. -/
theorem farRows_all : (List.range @@NF@@).all (fun i => fnCst i ||
@@tests@@ = true := by
  decide +kernel

/-- **The functions at infinity.** -/
theorem farFn {i : ℕ} (hi : i < @@NF@@) (hc : fnCst i = false) (hl : HasLim i) : FarFn i := by
  have h := List.all_eq_true.1 farRows_all i (List.mem_range.2 hi)
  simp only [hc, Bool.false_or, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with @@cases@@

@@fi@@
end @@NS@@
