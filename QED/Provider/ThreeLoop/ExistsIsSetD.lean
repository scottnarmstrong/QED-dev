/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.IsSetD
public import QED.Frozen.WickModel.IsOnePI
public import QED.Frozen.TwoLoop.LoopCount
import QED.ChainProof.SetDLinkReps

/-!
# Provider for `QED.ThreeLoop.exists_isSetD`

Proves the frozen theorem goal (MD₁) (Phase 5 Stage 3d packet, decision D-59) as
`QED.Provider.ThreeLoop.exists_isSetD`, with the binder convention of decision D-13 (no binders),
from `QED.ChainProof.SetDLink.exists_isSetD` (`QED/ChainProof/SetDLinkReps.lean`): the first of
the six set (d) representatives is 1PI, satisfies (Sd₁) and has three loops, by kernel
evaluation. This module must never import the frozen anchor.
-/

public section

open QED.WickModel (Contraction IsOnePI loopCount)

namespace QED.Provider.ThreeLoop

/-- (MD₁) (decision D-13 convention; no binders). -/
theorem exists_isSetD :
    ∃ C : Contraction 1 1 (fun _ : Fin 7 => Wick.VertexKind.gauge),
      IsOnePI C ∧ QED.ThreeLoop.IsSetD C ∧ loopCount C = 3 :=
  QED.ChainProof.SetDLink.exists_isSetD

end QED.Provider.ThreeLoop

end
