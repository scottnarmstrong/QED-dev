/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LinkFinal
public import QED.FourLoop.Results.GroupLimits
import QED.FourLoop.SetFour.RingLongLimit

/-!
# Group IV(a): the group theorem

Group IV(a) consists of the light-by-light vertex diagrams with an electron loop, or its
counterterm, in one of the three photons. `isOrderNineLimit_IVa` puts the parts together: the
insertion can be integrated first and is the renormalized one-loop vacuum polarization
(`Ring.isOrderNineLimit_IVa_iff_photon`); the metric part of this photon gives, by the Ward
identity, the light-by-light tensor (`tensorLimit_of_long`), and the longitudinal part does not
contribute (`tendsto_long`); the Pauli projection of the tensor at rest is a Euclidean integral
(`limitTensor_value`), and its limit without regulators is `a1EightSetIVa`.

The integral which defines `a1EightSetIVa` converges absolutely, by
`QED.TotalProof.Lbl.integrableOn_a1EightSetIVa`. The group has no counterterm shares: the only
counterterm vertices of its diagrams of order nine are `photonCt` of level `0`
(`IsSetIVa.counterterm`).
-/

@[expose] public section

namespace QED.FourLoop.Link

open QED.ChainPilot.KS (Physical)
open QED.WickModel (Params)
open QED.OrderNine
open QED.TotalProof.Lbl (a1EightSetIVa)

/-- **The light-by-light diagrams with one renormalized photon** converge, at the pair
`boostMomentum X.m Q`, `restMomentum X.m`, to the momentum transfer times `limitTensor` when the
prescription tends to zero. -/
theorem tensorLimit {X : Params} {D : Ct} (h : Physical X) (hd : lower X D) : TensorLimit X D h :=
  tensorLimit_of_long h hd fun _ h0 h1 t =>
    ⟨fun _ hε => (tendsto_long h D h0 h1 t).1 _ hε.1 hε.2, (tendsto_long h D h0 h1 t).2⟩

/-- **Group IV(a).** The light-by-light vertex diagrams with a one-loop vacuum polarization in one
photon have the coefficient `a1EightSetIVa` of `(α/π)⁴`. -/
theorem isOrderNineLimit_IVa : IsOrderNineLimit (fun C g => IsSetIVa C g) a1EightSetIVa :=
  isOrderNineLimit_IVa_of fun _ _ h hd => tensorLimit h hd

/-- Group IV(a) has no other coefficient. -/
theorem coefficient_IVa_iff {A : ℝ} :
    IsOrderNineLimit (fun C g => IsSetIVa C g) A ↔ A = a1EightSetIVa :=
  ⟨fun h => h.unique isOrderNineLimit_IVa, fun h => h ▸ isOrderNineLimit_IVa⟩

end QED.FourLoop.Link

end
