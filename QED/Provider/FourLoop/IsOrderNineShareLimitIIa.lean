/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.FourLoop.IsSetIIa
public import QED.Frozen.FourLoop.IsLevelTwoInsertion
public import QED.Frozen.FourLoop.IsTwoLoopVPShareOnShell
public import QED.Frozen.FourLoop.IsOrderNineShareLimit
public import QED.Frozen.FourLoop.A1EightSetIIa
public import QED.FourLoop.Groups.ShareBridge
public import QED.FourLoop.Results.GroupLimits
public import QED.FourLoop.Results.CoefficientValues
public import QED.FourLoop.Shares.Routed

/-!
# Provider for `QED.FourLoop.isOrderNineShareLimit_IIa`

The limit is proved in `QED.FourLoop.Results` for the explicit counterterm formulas and the
constants of the proofs; here it is put into the approved form.
This module must never import the frozen anchor.
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.OrderNine.Campaign QED.FourLoop
open QED.OrderNine.Campaign.Ledger (roster)
open QED.ChainPilot.Marked.Coil.Panel.Ports

namespace QED.Provider.FourLoop

/-- Proof of the frozen theorem `QED.FourLoop.isOrderNineShareLimit_IIa`. -/
theorem isOrderNineShareLimit_IIa :
    IsOrderNineShareLimit (fun C g => IsSetIIa C g ∨ IsLevelTwoInsertion C g)
      (fun P D s => Shares.IsTwoLoopVPShareOnShell P (electronFlavors P) D s)
      a1EightSetIIa := by
  rw [a1EightSetIIa_eq_result]
  refine isOrderNineShareLimit_of_value (Y := Single.contribution Single.scheme)
    (f := fun P => Shares.triple (Single.portion P)) (fun P D hp hd s => ?_)
    (fun P D p' p ε hε => ?_) fun _ he hm =>
      (lower_iff he hm).mp (FiftyFive.lower_at Single.sends.1 he hm)
  · exact ⟨Shares.eq_portionA hp hd, fun h => h ▸ Shares.portion_isTwoLoopVPShareOnShell hp hd⟩
  · rw [Single.contribution, two_loop_insertion, raw_IIa, raw_V]
    exact family_isSetIIa_or_levelTwo P D (Shares.triple (Single.portion P)) p' p hε

end QED.Provider.FourLoop

end
