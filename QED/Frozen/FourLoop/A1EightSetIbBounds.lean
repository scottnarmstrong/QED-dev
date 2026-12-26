-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.FourLoop.A1EightSetIb
public import QED.Provider.FourLoop.A1EightSetIbBounds

@[expose] public section

namespace QED.FourLoop

/-- **Rational bounds for the coefficient of group I(b).** -/
theorem a1EightSetIb_bounds :
    0.01532528290201293 < a1EightSetIb ∧ a1EightSetIb < 0.01532528290201343 :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact QED.Provider.FourLoop.a1EightSetIb_bounds
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end QED.FourLoop

end
-- FROZEN_ANCHOR_SUFFIX_END
