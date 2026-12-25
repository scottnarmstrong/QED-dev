/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.A1SixSetA
public import QED.Frozen.ThreeLoop.A1SixSetC
public import QED.Frozen.ThreeLoop.A2SixVac
public import QED.Frozen.VPChain.A1SixSetB

/-!
# Provider for `QED.ThreeLoop.a2SixVac_one`

Under development. This module will prove the frozen theorem goal
`QED.ThreeLoop.a2SixVac_one` (muon and tau terms at three loops, decision D-72) as
`QED.Provider.ThreeLoop.a2SixVac_one`, with the binder convention of decision D-13.
Until the frozen anchor is sealed, this module is quarantined: only the frozen anchor file may
import it (`scripts/check_frozen_anchors.py`). It must never import the frozen anchor.
-/
