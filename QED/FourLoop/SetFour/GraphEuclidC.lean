/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.GraphLimitC
public import QED.FourLoop.SetFour.JointHost

/-!
# Group IV(c) over Euclidean momenta

* `settles_chordC`, `settles_massC`: the terms of the graphs with an inner photon and with a mass
  insertion converge absolutely on the contour without shift, and their integrals are the limits of
  the integrals over the shifted contours;
* `linkProj_IVc_euclid`: the projection of the limit of IV(c) is a finite sum of absolutely
  convergent integrals over Euclidean momenta.
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.OrderNine.Campaign
open QED.TwoLoop.PauliZero (restMomentum)
open QED.ChainProof.SetECtNumLink (linkProj)
open QED.ChainProof.SetECtProj
open QED.ChainProof.SetEFixed (EntryLim VertexFun)
open Complex MeasureTheory Filter Topology

namespace QED.FourLoop.Ring

variable {P : Params} {D : Ct}

theorem settles_chordC (hp : Regulated P) (g : Fin 6 × Fin 8) (x : Fields × Fin 4 × Bool) :
    Settles (termC P (.inl g, x)) P.m (shiftC P (.inl g, x)) :=
  settle_chordC g.1 g.2 P x.2.1 x.2.2 hp.hm (mass_pos hp x.1) hp.hγ hp.hΛ

theorem settles_massC (hp : Regulated P) (g : Fin 6 × Fin 2) (x : Fields × Fin 4 × Bool) :
    Settles (termC P (.inr (.inr (.inl g)), x)) P.m (shiftC P (.inr (.inr (.inl g)), x)) :=
  settle_massC g.1 g.2 P x.2.1 x.2.2 hp.hm (mass_pos hp x.1) hp.hγ hp.hΛ

/-- **The projection of the limit of IV(c)** as a finite sum of absolutely convergent integrals over
Euclidean momenta. -/
theorem linkProj_IVc_euclid (hp : Regulated P) (hd : lower P D) {V : VertexFun}
    (hV : ∀ᶠ x in 𝓝 (restMomentum P.m, restMomentum P.m),
      EntryLim (fun ε p' p => amplitudeIVc P D p' p ε) x.1 x.2 (V x.1 x.2)) :
    linkProj P.m V = ∑ k, mainC P D k * (I ^ (termC P k).L *
      ∫ ℓ, (termC P k).proj P.m (shiftPt I 0 ℓ)) :=
  linkProj_IVc_rest hp hd hV (settles_chordC hp) (settles_massC hp)

end QED.FourLoop.Ring

end
