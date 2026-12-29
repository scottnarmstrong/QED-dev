/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

@@if moreimports@@
@@moreimports@@
@@else@@
public import @@NS@@.EndExplicit
@@fi@@
public import @@NS@@.EndShifts

/-!
@@head@@-/

@[expose] public section

open QED.DimReg.GaussCert

namespace @@NS@@

@@theorems@@/-- The bounds of this file. -/
def bndTab@@part@@ : List (ℕ × ℕ) := [
@@table@@]

/-- **The bounds of this file** in one form. -/
theorem bndTab@@part@@_ok : ∀ r ∈ bndTab@@part@@, FnBnd r.1 r.2 := by
  simp only [bndTab@@part@@, List.forall_mem_cons]
  exact ⟨
@@proofs@@⟩

end @@NS@@
