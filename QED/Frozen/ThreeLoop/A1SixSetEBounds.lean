-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.A1SixSetE
public import QED.Provider.ThreeLoop.A1SixSetEBounds

@[expose] public section

namespace QED.ThreeLoop

/-- (Se₄) **`A₁⁽⁶⁾(e)` to fourteen significant digits**: the constant (Se₃) lies strictly between
`0.90497926916749` and `0.90497926916750`, consistent with a 40-digit evaluation
`0.904 979 269 167 493 194 536 633 314 776 …` and with `(R₁) - (A₂) - (C₅) - (Sc₄) - (Sd₂)`
evaluated to the same precision. No pinned source prints a value for set (e). -/
theorem a1SixSetE_bounds : 0.90497926916749 < a1SixSetE ∧ a1SixSetE < 0.90497926916750 :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact QED.Provider.ThreeLoop.a1SixSetE_bounds
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end QED.ThreeLoop

end
-- FROZEN_ANCHOR_SUFFIX_END
