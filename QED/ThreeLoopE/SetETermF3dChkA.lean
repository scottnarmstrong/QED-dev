/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETermF3dData
public import QED.ThreeLoopE.SetETermF3dChkA0
public import QED.ThreeLoopE.SetETermF3dChkA1
public import QED.ThreeLoopE.SetETermF3dChkA2

/-!
# The leading part of the numerator of f3d along the block `A`

The sum of the three groups, and the check that four times it is the numerator of the term.
Generated.
-/

public section

namespace QED.ThreeLoopE.TermEq

open SetEGauss SetEF3d QED.ChainProof.SetDModel QED.Algebra.IBPCert.Sector

/-- The groups of powers of `d` with their leading parts. -/
@[expose] def f3dAGrp : List (List ℕ × DomPoly) :=
  [([0, 1], f3dATopD0), ([2, 3], f3dATopD1), ([4, 5], f3dATopD2)]

/-- The packed leading part. -/
@[expose] noncomputable def f3dATop : DomPoly := tree 40 (f3dAGrp.map Prod.snd)

theorem f3d_numA : lOK f3dATab 4 f3dATop f3dA.num = true := by decide +kernel

end QED.ThreeLoopE.TermEq
