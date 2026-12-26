-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.FourLoop.IsSetIb
public import QED.Frozen.FourLoop.IsOrderNineLimit
public import QED.Frozen.FourLoop.A1EightSetIb
public import QED.Provider.FourLoop.IsOrderNineLimitIb

@[expose] public section

namespace QED.FourLoop

/-- **Group I(b): one second-order and one fourth-order vacuum polarization on the photon of the
one-loop vertex.** The graphs are 6 diagrams with nine `gauge` vertices and their
vacuum-polarization counterterm graphs, 54 in all (`card_Ib`). The fourth-order element includes
graphs with a level-`0` electron counterterm on its closed loop. -/
theorem isOrderNineLimit_Ib :
    IsOrderNineLimit (fun C g => IsSetIb C g) a1EightSetIb :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact QED.Provider.FourLoop.isOrderNineLimit_Ib
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end QED.FourLoop

end
-- FROZEN_ANCHOR_SUFFIX_END
