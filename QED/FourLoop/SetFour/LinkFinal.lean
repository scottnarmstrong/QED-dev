/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LinkTensor
public import QED.FourLoop.SetFour.LinkValue
import QED.FourLoop.SetFour.LinkTotal

/-!
# The limit of the light-by-light diagrams with one renormalized photon

`tensorLimit_of_long`: at the pair `boostMomentum X.m Q`, `restMomentum X.m` the amplitude
converges to the momentum transfer times `limitTensor` when the prescription tends to zero, provided
the longitudinal parts of the renormalized photon are integrable and add up to zero in the limit
(`LongZero`).
-/

@[expose] public section

namespace QED.FourLoop.Link

open QED.TwoLoop.PauliZero (restMomentum boostMomentum)
open QED.ChainPilot.KS (Physical)
open QED.WickModel (Params)
open QED.OrderNine

variable {X : Params} {D : Ct}

theorem tensorLimit_of_long (h : Physical X) (hd : lower X D)
    (hL : ∀ Q, 0 < Q → Q < topQ X → LongZero X D (boostMomentum X.m Q) (restMomentum X.m)) :
    TensorLimit X D h := fun Q h0 h1 =>
  tendsto_amplitude h hd ⟨h0.le, h1.le⟩
    (fun _ hε ρ α β hG => total_zero h D hε ⟨h0, h1⟩ ρ α β hG) (hL Q h0 h1)

end QED.FourLoop.Link

end
