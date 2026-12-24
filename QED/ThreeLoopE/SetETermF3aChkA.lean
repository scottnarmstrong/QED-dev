/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetETermF3aData
public import QED.ThreeLoopE.SetETermF3aChkA0
public import QED.ThreeLoopE.SetETermF3aChkA1
public import QED.ThreeLoopE.SetETermF3aChkA2

/-!
# The leading part of the numerator of f3a along the block `A`

The sum of the three groups, and the check that four times it is the numerator of the term.
Generated.
-/

public section

namespace QED.ThreeLoopE.TermEq

open SetEGauss SetEF3a QED.ChainProof.SetDModel QED.Algebra.IBPCert.Sector

/-- The groups of powers of `d` with their leading parts. -/
@[expose] def f3aAGrp : List (List ℕ × DomPoly) :=
  [([0, 1], f3aATopD0), ([2, 3], f3aATopD1), ([4, 5], f3aATopD2)]

/-- The packed leading part. -/
@[expose] noncomputable def f3aATop : DomPoly := tree 40 (f3aAGrp.map Prod.snd)

theorem f3a_numA : lOK f3aATab 4 f3aATop f3aA.num = true := by decide +kernel

end QED.ThreeLoopE.TermEq
