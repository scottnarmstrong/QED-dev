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

/-!
# Provider for `QED.ThreeLoop.a1SixSet_sum_eq_a1SixLR`

Under development. This module will prove the frozen theorem goal
`QED.ThreeLoop.a1SixSet_sum_eq_a1SixLR` (Phase 5 set (e) and total packet, decision D-64) as
`QED.Provider.ThreeLoop.a1SixSet_sum_eq_a1SixLR`, with the binder convention of decision D-13.
Until the frozen anchor is sealed, this module is quarantined: only the frozen anchor file may
import it (`scripts/check_frozen_anchors.py`). It must never import the frozen anchor.
-/
