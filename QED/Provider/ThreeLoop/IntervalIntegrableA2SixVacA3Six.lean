/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.KappaFour
public import QED.Frozen.ThreeLoop.PiHatFour
public import QED.Frozen.ThreeLoop.PiHatTwo

/-!
# Provider for `QED.ThreeLoop.intervalIntegrable_a2SixVac_a3Six`

Under development. This module will prove the frozen theorem goal
`QED.ThreeLoop.intervalIntegrable_a2SixVac_a3Six` (muon and tau terms at three loops, decision D-72) as
`QED.Provider.ThreeLoop.intervalIntegrable_a2SixVac_a3Six`, with the binder convention of decision D-13.
Until the frozen anchor is sealed, this module is quarantined: only the frozen anchor file may
import it (`scripts/check_frozen_anchors.py`). It must never import the frozen anchor.
-/
