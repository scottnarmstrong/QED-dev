/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.SchwingerDil
public import QED.ThreeLoopE.SetEF3cFacet

/-!
# The split of the polynomial of `f3c` by degree

The terms of degree 3 and 4 of `f3cFacetG` are `U` and `Φ`.
-/

@[expose] public section

open QED.DimReg.Sector QED.DimReg.LineCont

namespace QED.ThreeLoopE

/-- **The split of `f3c`**: 36 terms of degree 3 and 101 terms of degree 4. -/
def f3cSplit : f3cFacet.Split where
  l := 3
  U := f3cFacetG.filter fun t => Nat.beq t.1.sum 3
  Φ := f3cFacetG.filter fun t => !Nat.beq t.1.sum 3
  perm := (List.filter_append_perm _ _).symm
  Lp_eq := rfl
  ne_nil := by decide +kernel
  degU := by decide +kernel
  degΦ := by decide +kernel
  degRow := by decide +kernel

end QED.ThreeLoopE
