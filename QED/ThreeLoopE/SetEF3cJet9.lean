/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.SplitJet
public import QED.ThreeLoopE.SetEF3cPSplit
public import QED.ThreeLoopE.SetEF3cSplit
public import QED.ThreeLoopE.SetEF3cValFamily

/-!
# The polynomials of `f3c` in nine variables, on two parents

`U` and `Φ` of the nine denominators of `f3c` are the terms of degree 3 and 4 of `f3cLP`. The
integrals of `f3c` with nonpositive ninth power live on the lines 1–8 (`f3cSplit9`), those with
nonpositive third power on the lines 1, 2, 4–9 (`f3cPSplit9`).
-/

@[expose] public section

open QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.ThreeLoop

namespace QED.ThreeLoopE

/-- The first Symanzik polynomial of `f3c`. -/
def f3cU9 : ZPoly := f3cLP.filter fun t => Nat.beq t.1.sum 3

/-- The second Symanzik polynomial of `f3c`. -/
def f3cΦ9 : ZPoly := f3cLP.filter fun t => !Nat.beq t.1.sum 3

/-- **The split of `f3c` in nine variables**, over the lines 1–8. -/
def f3cSplit9 : f3cSplit.Jet 9 where
  g := Fin.castLEEmb (by decide)
  U := f3cU9
  Φ := f3cΦ9
  degU := by decide +kernel
  degΦ := by decide +kernel
  faceU := FacetFamily.Split.face_of_check _ _ _ (by decide +kernel)
  faceΦ := FacetFamily.Split.face_of_check _ _ _ (by decide +kernel)

/-- **The split of `f3c` in nine variables**, over the lines 1, 2, 4–9. -/
def f3cPSplit9 : f3cPSplit.Jet 9 where
  g := Fin.succAboveEmb 2
  U := f3cU9
  Φ := f3cΦ9
  degU := by decide +kernel
  degΦ := by decide +kernel
  faceU := FacetFamily.Split.face_of_check _ _ _ (by decide +kernel)
  faceΦ := FacetFamily.Split.face_of_check _ _ _ (by decide +kernel)

end QED.ThreeLoopE
