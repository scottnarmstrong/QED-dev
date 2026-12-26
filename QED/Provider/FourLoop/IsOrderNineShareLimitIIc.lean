/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.FourLoop.IsSetIIc
public import QED.Frozen.FourLoop.IsLevelTwoInsertion
public import QED.Frozen.FourLoop.IsVPChainTwoShareOnShell
public import QED.Frozen.FourLoop.IsOrderNineShareLimit
public import QED.Frozen.FourLoop.A1EightSetIIc
public import QED.FourLoop.Groups.ShareBridge
public import QED.FourLoop.Results.GroupLimits
public import QED.FourLoop.Results.CoefficientValues
public import QED.FourLoop.Shares.Routed

/-!
# Provider for `QED.FourLoop.isOrderNineShareLimit_IIc`

The limit is proved in `QED.FourLoop.Results` for the explicit counterterm formulas and the
constants of the proofs; here it is put into the approved form.
This module must never import the frozen anchor.
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.OrderNine.Campaign QED.FourLoop
open QED.OrderNine.Campaign.Ledger (roster)
open QED.ChainPilot.Marked.Coil.Panel.Ports

namespace QED.Provider.FourLoop

/-- Proof of the frozen theorem `QED.FourLoop.isOrderNineShareLimit_IIc`. -/
theorem isOrderNineShareLimit_IIc :
    IsOrderNineShareLimit (fun C g => IsSetIIc C g ∨ IsLevelTwoInsertion C g)
      (fun P D s => Shares.IsVPChainTwoShareOnShell P (electronFlavors P) D s)
      a1EightSetIIc := by
  rw [a1EightSetIIc_eq_value]
  refine isOrderNineShareLimit_of_value (Y := Balance.contribution Single.scheme)
    (f := fun P => Shares.triple (Balance.portion P)) (fun P D hp hd s => ?_)
    (fun P D p' p ε hε => ?_) fun _ he hm =>
      (lower_iff he hm).mp (Nineteen.lower_bound Single.sends.2.2 he hm)
  · exact ⟨Shares.eq_portionC hp hd, fun h => h ▸ Shares.portion_isVPChainTwoShareOnShell hp hd⟩
  · rw [Balance.contribution, same_line, raw_IIc, raw_V]
    exact family_isSetIIc_or_levelTwo P D (Shares.triple (Balance.portion P)) (Single.portion P)
      p' p hε

end QED.Provider.FourLoop

end
