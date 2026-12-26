-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.VPChain.IsVPChain
public import QED.Frozen.FourLoop.IsOrderNineLimit
public import QED.Frozen.FourLoop.A1EightSetIa
public import QED.Provider.FourLoop.IsOrderNineLimitIa

@[expose] public section

namespace QED.FourLoop

/-- **Group I(a): three second-order vacuum polarizations on the photon of the one-loop vertex.**
The graphs are one diagram with nine `gauge` vertices and those in which some of the three bubbles
are replaced by a level-`0` `photonCt`, `3³ = 27` in all (each of the three is the bubble or one of
the two field pairings of the `photonCt`; `QED.OrderNine.Seven.counts` proves this number for the
list of graphs used in the proof). -/
theorem isOrderNineLimit_Ia :
    IsOrderNineLimit (fun C _ => VPChain.IsVPChain 3 C) a1EightSetIa :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact QED.Provider.FourLoop.isOrderNineLimit_Ia
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end QED.FourLoop

end
-- FROZEN_ANCHOR_SUFFIX_END
