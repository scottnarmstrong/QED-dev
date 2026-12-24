/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.SchwingerDil
public import QED.ThreeLoopE.SetEF3hFacet

/-!
# The split of the polynomial of `f3h` by degree

The terms of degree 3 and 4 of `f3hFacetG` are `U` and `Φ`. Hence `Split.hasVal_schw` holds for
the Schwinger densities of `f3h` with positive labels.
-/

@[expose] public section

open QED.DimReg.Sector QED.DimReg.LineCont

namespace QED.ThreeLoopE

/-- **The split of `f3h`**: 12 terms of degree 3 and 23 terms of degree 4. -/
def f3hSplit : f3hFacet.Split where
  l := 3
  U := f3hFacetG.filter fun t => Nat.beq t.1.sum 3
  Φ := f3hFacetG.filter fun t => !Nat.beq t.1.sum 3
  perm := (List.filter_append_perm _ _).symm
  Lp_eq := rfl
  ne_nil := by decide +kernel
  degU := by decide +kernel
  degΦ := by decide +kernel
  degRow := by decide +kernel

end QED.ThreeLoopE
