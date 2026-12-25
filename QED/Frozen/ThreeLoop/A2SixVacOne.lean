-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.A1SixSetA
public import QED.Frozen.ThreeLoop.A1SixSetC
public import QED.Frozen.ThreeLoop.A2SixVac
public import QED.Frozen.VPChain.A1SixSetB
public import QED.Provider.ThreeLoop.A2SixVacOne

@[expose] public section

namespace QED.ThreeLoop

/-- (Mu₇) Check of (Mu₂)–(Mu₄) against the sealed constants: for a loop of the electron's own mass
the 18 diagrams are the sets (a), (c) and three times the chain (b). -/
theorem a2SixVac_one : a2SixVac 1 = a1SixSetA + a1SixSetC + 3 * VPChain.a1SixSetB :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact QED.Provider.ThreeLoop.a2SixVac_one
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end QED.ThreeLoop

end
-- FROZEN_ANCHOR_SUFFIX_END
