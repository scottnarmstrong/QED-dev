-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.FourLoop.A1EightSetIIc
public import QED.Provider.FourLoop.A1EightSetIIcBounds

@[expose] public section

namespace QED.FourLoop

/-- **Rational bounds for the coefficient of group II(c).** -/
theorem a1EightSetIIc_bounds :
    -0.07345215351888869 < a1EightSetIIc ∧ a1EightSetIIc < -0.07345215351888816 :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact QED.Provider.FourLoop.a1EightSetIIc_bounds
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end QED.FourLoop

end
-- FROZEN_ANCHOR_SUFFIX_END
