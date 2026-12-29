/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import @@NS@@.EndChecks

/-!
# The functions of @@NAME@@ that do not converge on the mass shell

* `edgeRows`: the rows of the checks, `edgeRows_ok`;
* `edgeFn`: **the bound `t ^ (-1 / 16)` near `t = 0`**, for each function without the mark `fnConv`.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.Ends

namespace @@NS@@

/-- The rows of the functions that do not converge on the mass shell. -/
def edgeRows : List (ℕ × ℕ × List (ℕ × ℕ) × Flat) := [
@@rows@@]

/-- All rows of this list pass their check. -/
theorem edgeRows_ok : edgeRows.all edgeRow = true := by decide +kernel

@@if manyfunctions@@
/-- Each function without the mark `fnConv` has a row. -/
theorem edgeRows_all : covered @@NF@@ (fun i => !fnConv i) (edgeRows.map Prod.fst) = true := by
  decide +kernel

/-- **The functions near the mass shell.** -/
theorem edgeFn {i : ℕ} (hi : i < @@NF@@) (hc : fnConv i = false) : EdgeFn i := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (mem_of_covered edgeRows_all hi (by rw [hc, Bool.not_false]))
  exact edgeFn_of_row (List.all_eq_true.1 edgeRows_ok r hr)

@@else@@
/-- Each function without the mark `fnConv` has a row. -/
theorem edgeRows_all : (List.range @@NF@@).all (fun i => fnConv i ||
    edgeRows.any fun r => Nat.beq r.1 i) = true := by
  decide +kernel

/-- **The functions near the mass shell.** -/
theorem edgeFn {i : ℕ} (hi : i < @@NF@@) (hc : fnConv i = false) : EdgeFn i := by
  have h := List.all_eq_true.1 edgeRows_all i (List.mem_range.2 hi)
  simp only [hc, Bool.false_or, List.any_eq_true] at h
  obtain ⟨r, hr, h1⟩ := h
  exact Nat.eq_of_beq_eq_true h1 ▸ edgeFn_of_row (List.all_eq_true.1 edgeRows_ok r hr)

@@fi@@
end @@NS@@
