/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.A1SixSetD
import QED.ChainProof.SetDLinkBounds

/-!
# Provider for `QED.ThreeLoop.a1SixSetD_bounds`

Proves the frozen theorem goal (Sd₃) (Phase 5 Stage 3d packet, decision D-59) as
`QED.Provider.ThreeLoop.a1SixSetD_bounds`, with the binder convention of decision D-13 (no
binders), from `QED.ChainProof.SetDLink.a1SixSetD_bounds_link`
(`QED/ChainProof/SetDLinkBounds.lean`), which encloses the frozen constant from kernel-checked
bounds on `π`, `ln 2`, `ζ(3)`, `ζ(5)` and `Li₄(1/2)`. This module must never import the
frozen anchor.
-/

public section

namespace QED.Provider.ThreeLoop

/-- (Sd₃) (decision D-13 convention; no binders). -/
theorem a1SixSetD_bounds :
    0.37100529210722 < QED.ThreeLoop.a1SixSetD ∧ QED.ThreeLoop.a1SixSetD < 0.37100529210723 :=
  QED.ChainProof.SetDLink.a1SixSetD_bounds_link

end QED.Provider.ThreeLoop

end
