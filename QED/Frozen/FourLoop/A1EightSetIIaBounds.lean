-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.FourLoop.A1EightSetIIa
public import QED.Provider.FourLoop.A1EightSetIIaBounds

@[expose] public section

namespace QED.FourLoop

/-- **Rational bounds for the coefficient of group II(a).** -/
theorem a1EightSetIIa_bounds :
    -0.420482262508962276527470333839 < a1EightSetIIa ∧
      a1EightSetIIa < -0.420482262508962276527470333838 :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact QED.Provider.FourLoop.a1EightSetIIa_bounds
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end QED.FourLoop

end
-- FROZEN_ANCHOR_SUFFIX_END
