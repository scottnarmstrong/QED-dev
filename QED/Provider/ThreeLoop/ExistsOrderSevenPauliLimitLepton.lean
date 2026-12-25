/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.A1SixLR
public import QED.Frozen.ThreeLoop.A1SixSetD
public import QED.Frozen.ThreeLoop.A2SixVac
public import QED.Frozen.ThreeLoop.A3Six
public import QED.Frozen.ThreeLoop.IsOrderSevenPauliLimit
public import QED.Frozen.ThreeLoop.IsSetD
public import QED.Frozen.WickModel.IsOnePI

/-!
# Provider for `QED.ThreeLoop.exists_isOrderSevenPauliLimit_lepton`

Under development. This module will prove the frozen theorem goal
`QED.ThreeLoop.exists_isOrderSevenPauliLimit_lepton` (muon and tau terms at three loops, decision D-72) as
`QED.Provider.ThreeLoop.exists_isOrderSevenPauliLimit_lepton`, with the binder convention of decision D-13.
Until the frozen anchor is sealed, this module is quarantined: only the frozen anchor file may
import it (`scripts/check_frozen_anchors.py`). It must never import the frozen anchor.
-/
