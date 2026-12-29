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

@@if manyfunctions@@
@@tables@@/-- The numbers of all functions with a row. -/
def shellIndices : List ℕ :=
@@indices@@

/-- Each function that is marked as convergent on the mass shell has a row. -/
theorem shellIndices_all : covered @@NF@@ fnConv shellIndices = true := by decide +kernel

/-- Each function with a row has the limit. -/
theorem shellFn_of_mem : ∀ i ∈ shellIndices, ShellFn i := by
  simp only [shellIndices, List.forall_mem_append, List.forall_mem_map]
  exact ⟨
@@proofs@@⟩

/-- **The functions on the mass shell.** -/
theorem shellFn {i : ℕ} (hi : i < @@NF@@) (hc : fnConv i = true) : ShellFn i :=
  shellFn_of_mem i (mem_of_covered shellIndices_all hi hc)

@@else@@
@@tables@@/-- Each function that is marked as convergent on the mass shell has a row. -/
theorem shellRows_all : (List.range @@NF@@).all (fun i => !(fnConv i) ||
@@tests@@) = true := by
  decide +kernel

/-- **The functions on the mass shell.** -/
theorem shellFn {i : ℕ} (hi : i < @@NF@@) (hc : fnConv i = true) : ShellFn i := by
  have h := List.all_eq_true.1 shellRows_all i (List.mem_range.2 hi)
  simp only [hc, Bool.not_true, Bool.false_or, @@orlemma@@List.any_eq_true] at h
  rcases h with @@cases@@

@@fi@@
end @@NS@@
