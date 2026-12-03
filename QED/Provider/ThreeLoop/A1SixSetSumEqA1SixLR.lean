/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.A1SixSetA
public import QED.Frozen.VPChain.A1SixSetB
public import QED.Frozen.ThreeLoop.A1SixSetC
public import QED.Frozen.ThreeLoop.A1SixSetD
public import QED.Frozen.ThreeLoop.A1SixSetE
public import QED.Frozen.ThreeLoop.A1SixLR

import Mathlib.Tactic.Ring
/-!
# Provider for `QED.ThreeLoop.a1SixSet_sum_eq_a1SixLR`

Proves (CST) by comparing the coefficients of the frozen closed forms.
The export uses the binder convention of decision D-13.
Until the frozen anchor is sealed, this module is quarantined: only the frozen anchor file may
import it (`scripts/check_frozen_anchors.py`). It must never import the frozen anchor.
-/

public section

namespace QED.Provider.ThreeLoop

open QED.ThreeLoop

/-- (CST) The five set constants sum to the Laporta–Remiddi closed form. -/
theorem a1SixSet_sum_eq_a1SixLR :
    a1SixSetA + VPChain.a1SixSetB + a1SixSetC + a1SixSetD + a1SixSetE = a1SixLR := by
  unfold a1SixSetA VPChain.a1SixSetB a1SixSetC a1SixSetD a1SixSetE a1SixLR
  ring

end QED.Provider.ThreeLoop

end
