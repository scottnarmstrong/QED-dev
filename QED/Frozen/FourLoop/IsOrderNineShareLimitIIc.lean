-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.FourLoop.IsSetIIc
public import QED.Frozen.FourLoop.IsLevelTwoInsertion
public import QED.Frozen.FourLoop.IsVPChainTwoShareOnShell
public import QED.Frozen.FourLoop.IsOrderNineShareLimit
public import QED.Frozen.FourLoop.A1EightSetIIc
public import QED.Provider.FourLoop.IsOrderNineShareLimitIIc

@[expose] public section

namespace QED.FourLoop

/-- **Group II(c): two second-order vacuum polarizations on the same photon of the two-loop
vertex.** The graphs are 12 diagrams with nine `gauge` vertices, 153 with the counterterm graphs of
lower level (`card_IIc`), and the five graphs with one level-`2` electron counterterm
(`card_levelTwoInsertion`). The level-`2` electron counterterms are the triple `s` that puts the
electron on shell when only the chain of two second-order vacuum polarizations on the one-loop
photon is taken into account (`Shares.IsVPChainTwoShareOnShell`); this triple exists and is
unique. -/
theorem isOrderNineShareLimit_IIc :
    IsOrderNineShareLimit (fun C g => IsSetIIc C g ∨ IsLevelTwoInsertion C g)
      (fun P D s => Shares.IsVPChainTwoShareOnShell P (electronFlavors P) D s)
      a1EightSetIIc :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact QED.Provider.FourLoop.isOrderNineShareLimit_IIc
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end QED.FourLoop

end
-- FROZEN_ANCHOR_SUFFIX_END
