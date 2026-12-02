/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.IsSetD
public import QED.Frozen.ThreeLoop.IsSetA
public import QED.Frozen.ThreeLoop.IsSetC
public import QED.Frozen.VPChain.IsVPChain
import QED.ChainProof.SetDLinkDisjoint

/-!
# Provider for `QED.ThreeLoop.isSetD_disjoint`

Proves the frozen theorem goal (MD₂) (Phase 5 Stage 3d packet, decision D-59) as
`QED.Provider.ThreeLoop.isSetD_disjoint`, with the binder convention of decision D-13, from
`QED.ChainProof.SetDLink.isSetD_disjoint` (`QED/ChainProof/SetDLinkDisjoint.lean`). This module
must never import the frozen anchor.
-/

public section

open QED.WickModel (Contraction)

namespace QED.Provider.ThreeLoop

/-- (MD₂), with implicit data binders (decision D-13). -/
theorem isSetD_disjoint {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
    {g : Graded.Grading κ} :
    ¬ (QED.ThreeLoop.IsSetD C ∧ QED.ThreeLoop.IsSetA C) ∧
      ¬ (QED.ThreeLoop.IsSetD C ∧ VPChain.IsVPChain 2 C) ∧
      ¬ (QED.ThreeLoop.IsSetD C ∧ QED.ThreeLoop.IsSetC C g) :=
  QED.ChainProof.SetDLink.isSetD_disjoint C g

end QED.Provider.ThreeLoop

end
