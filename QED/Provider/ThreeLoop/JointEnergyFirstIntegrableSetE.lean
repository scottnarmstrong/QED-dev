/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.IsOpenLineOnly
public import QED.Frozen.WickModel.IsOnePI
public import QED.Frozen.TwoLoop.JointEnergyFirstIntegrable
public import QED.Frozen.TwoLoop.LineMomentum
public import QED.Frozen.TwoLoop.LoopCount
public import QED.Frozen.Graded.RegulatedAmplitude
public import QED.Frozen.Graded.GradedOrder

/-!
# Provider for `QED.ThreeLoop.jointEnergyFirstIntegrable_setE`

Under development. This module will prove the frozen theorem goal
`QED.ThreeLoop.jointEnergyFirstIntegrable_setE` (Phase 5 set (e) and total packet, decision D-64) as
`QED.Provider.ThreeLoop.jointEnergyFirstIntegrable_setE`, with the binder convention of decision
D-13.
Until the frozen anchor is sealed, this module is quarantined: only the frozen anchor file may
import it (`scripts/check_frozen_anchors.py`). It must never import the frozen anchor.
-/
