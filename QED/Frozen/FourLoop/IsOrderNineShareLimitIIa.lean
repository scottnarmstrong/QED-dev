-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.FourLoop.IsSetIIa
public import QED.Frozen.FourLoop.IsLevelTwoInsertion
public import QED.Frozen.FourLoop.IsTwoLoopVPShareOnShell
public import QED.Frozen.FourLoop.IsOrderNineShareLimit
public import QED.Frozen.FourLoop.A1EightSetIIa
public import QED.Provider.FourLoop.IsOrderNineShareLimitIIa

@[expose] public section

namespace QED.FourLoop

/-- **Group II(a): one fourth-order vacuum polarization on one photon of the two-loop vertex.** The
graphs are 36 diagrams with nine `gauge` vertices, 153 with the counterterm graphs of lower level
(`card_IIa`), and the five graphs with one level-`2` electron counterterm
(`card_levelTwoInsertion`). The level-`2` electron counterterms are the triple `s` that puts the
electron on shell when only the fourth-order vacuum polarization on the one-loop photon is taken
into account (`Shares.IsTwoLoopVPShareOnShell`); this triple exists and is unique. -/
theorem isOrderNineShareLimit_IIa :
    IsOrderNineShareLimit (fun C g => IsSetIIa C g ∨ IsLevelTwoInsertion C g)
      (fun P D s => Shares.IsTwoLoopVPShareOnShell P (electronFlavors P) D s)
      a1EightSetIIa :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact QED.Provider.FourLoop.isOrderNineShareLimit_IIa
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end QED.FourLoop

end
-- FROZEN_ANCHOR_SUFFIX_END
