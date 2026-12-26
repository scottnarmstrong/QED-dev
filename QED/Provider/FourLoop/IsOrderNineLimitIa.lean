/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.VPChain.IsVPChain
public import QED.Frozen.FourLoop.IsOrderNineLimit
public import QED.Frozen.FourLoop.A1EightSetIa
public import QED.FourLoop.Groups.ShareBridge
public import QED.FourLoop.Results.GroupLimits
public import QED.FourLoop.Results.CoefficientValues
public import QED.FourLoop.Shares.Routed

/-!
# Provider for `QED.FourLoop.isOrderNineLimit_Ia`

The limit is proved in `QED.FourLoop.Results` for the constants of the proofs; here it is put into
the approved form.
This module must never import the frozen anchor.
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.OrderNine.Campaign QED.FourLoop
open QED.OrderNine.Campaign.Ledger (roster)
open QED.ChainPilot.Marked.Coil.Panel.Ports

namespace QED.Provider.FourLoop

/-- Proof of the frozen theorem `QED.FourLoop.isOrderNineLimit_Ia`. -/
theorem isOrderNineLimit_Ia :
    IsOrderNineLimit (fun C _ => VPChain.IsVPChain 3 C) a1EightSetIa := by
  rw [a1EightSetIa_eq_moment]
  exact isOrderNineLimit_iff.mpr fun _ he hm => (lower_iff he hm).mp (triple_lower he hm)

end QED.Provider.FourLoop

end
