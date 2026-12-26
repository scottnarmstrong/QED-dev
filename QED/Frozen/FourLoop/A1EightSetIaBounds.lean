-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.FourLoop.A1EightSetIa
public import QED.Provider.FourLoop.A1EightSetIaBounds

@[expose] public section

namespace QED.FourLoop

/-- **Rational bounds for the coefficient of group I(a).** -/
theorem a1EightSetIa_bounds :
    0.0008768658588899899 < a1EightSetIa ∧ a1EightSetIa < 0.0008768658588899911 :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact QED.Provider.FourLoop.a1EightSetIa_bounds
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end QED.FourLoop

end
-- FROZEN_ANCHOR_SUFFIX_END
