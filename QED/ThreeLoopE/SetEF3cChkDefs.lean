/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEGaussRun
public import QED.ThreeLoopE.SetEGaussGrade
public import QED.ThreeLoopE.SetEF3cDefs

/-!
# Data of the kernel checks for the numerator of f3c

The powers `cNu` as a list, the changes of the loop momenta, and the packed leading part `cLeadL`.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3c

open SetEGauss QED.ChainProof.SetDModel QED.Algebra.IBPCert.Sector

/-- The powers to which the labels are lifted. -/
def cNuL : List ℤ := [1, 1, 1, 2, 2, 2, 2, 2, 0]

/-- The momenta `k₁, k₂ + k₁, k₃`. -/
def cA12 : Fin 3 → Fin 3 → ℤ := ![![1, 0, 0], ![-1, 1, 0], ![0, 0, 1]]

/-- The momenta `k₁, k₂ + k₃, k₃`. -/
def cA32 : Fin 3 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 1, -1], ![0, 0, 1]]

/-- The exchange of `k₁` and `k₃`. -/
def cASwap : Fin 3 → Fin 3 → ℤ := ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]]

/-- The packed monomials of the table `cGTable`. -/
def cGKey (r : ℕ × ℕ × ℕ × List ℤ) : ℕ :=
  r.1 * domVar 6 + (r.2.1 * domVar 7 + r.2.2.1 * domVar 8)

/-- The packed form of the table `cGTable`. -/
noncomputable def cGL : DomPoly := tree 6 (cGTable.map fun r =>
  eShift (fun _ => true) (cGKey r) 1 (eCo 1 0 r.2.2.2))

/-- The packed factors of the leading part. -/
def cLeadF : List DomPoly := [[(0, 16)], [(0, -1), (domVar 9, 1)], [(0, -2), (domVar 9, 1)],
  [(0, -2), (domVar 9, 1)], [(0, 2), (domVar 9, 1)], [(0, 4), (domVar 9, 1)],
  [(1, -2), (2, -2), (domVar 9 + 2, 1)]]

/-- The packed leading part. -/
noncomputable def cLeadL : DomPoly := cLeadF.foldr (eMul fun _ => true) cGL

end QED.ThreeLoopE.SetEF3c
