/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.FourLoop.IsSetIb
public import QED.Frozen.FourLoop.IsOrderNineLimit
public import QED.Frozen.FourLoop.A1EightSetIb
public import QED.FourLoop.Groups.ShareBridge
public import QED.FourLoop.Results.GroupLimits
public import QED.FourLoop.Results.CoefficientValues
public import QED.FourLoop.Shares.Routed

/-!
# Provider for `QED.FourLoop.isOrderNineLimit_Ib`

The limit is proved in `QED.FourLoop.Results` for the constants of the proofs; here it is put into
the approved form.
This module must never import the frozen anchor.
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.OrderNine.Campaign QED.FourLoop
open QED.OrderNine.Campaign.Ledger (roster)
open QED.ChainPilot.Marked.Coil.Panel.Ports

namespace QED.Provider.FourLoop

/-- Proof of the frozen theorem `QED.FourLoop.isOrderNineLimit_Ib`. -/
theorem isOrderNineLimit_Ib :
    IsOrderNineLimit (fun C g => IsSetIb C g) a1EightSetIb := by
  rw [a1EightSetIb_eq_mixed]
  exact isOrderNineLimit_iff.mpr fun _ he hm => by
    have h := ChainPilot.Mixed.mixed_value he hm
    rwa [mixed_selected] at h

end QED.Provider.FourLoop

end
