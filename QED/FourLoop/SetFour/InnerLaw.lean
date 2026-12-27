/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.GraphGroupD
public import QED.FourLoop.SetFour.LinkValue

/-!
# Group IV(d): covariance, mirror symmetry and reality

`amplitudeIVd_law`: the limit of the 18 graphs at fixed regulators has the three symmetries which
the Pauli form factor needs. They hold for every group of the table of the graphs of order nine.
-/

@[expose] public section

open QED.WickModel (Params)
open QED.OrderNine QED.OrderNine.Campaign
open QED.ChainPilot.KS (Physical)

namespace QED.FourLoop.InnerLight

/-- Covariance, mirror symmetry and reality of the graphs of IV(d). -/
theorem amplitudeIVd_law {X : Params} {D : Ct} (h : Physical X) (hd : lower X D) :
    Soft.Law Ring.amplitudeIVd X D := by
  rw [← Ring.shapeAmplitude_IVd, ← raw_IVd]
  exact Soft.job h.toRegulated hd (by decide) (by decide)

end QED.FourLoop.InnerLight

end
