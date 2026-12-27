/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.ShapesC

/-!
# The shape of the four-loop group I(d)

A predicate on a contraction of `⟨Ψ(x) Ψ̄(y) A(z)⟩` and the levels of its counterterm vertices,
built on `IsVPElement`, `OnOpenLine` and `SameElement` like the shapes of the other groups. The
group is defined in Kinoshita, Nio, arXiv:hep-ph/0507249, section III; its name is also used in
Aoyama, Hayakawa, Kinoshita, Nio, arXiv:1205.5368, Table I.
-/

@[expose] public section

open QED.WickModel (Contraction)

namespace QED.FourLoop

variable {N : ℕ} {κ : Fin N → Wick.VertexKind}

/-- **Group I(d): the sixth-order vacuum polarization with a single closed electron loop on the
photon of the one-loop vertex.** There are photon fields `s, x, y, t` such that:
* the photon leaves the open line at `s`, contracted with `x`;
* `x` and `y` are the two outer photon fields of one vacuum-polarization element of order `e⁶`: it
  is not on the open line, and each other photon field of it is contracted with a photon field of
  the same element;
* the photon comes back to the open line at `t`, contracted with `y`;
* every vertex is on the open line or in this element.

At total graded order `9`, with the 1PI filter, the open line is the one-loop vertex with three
`gauge` vertices, and the predicate selects:
* **15 diagrams** with nine `gauge` vertices: a closed loop of six `gauge` vertices, two of them on
  the photon of the one-loop vertex and the other four joined in pairs by two photons;
* 53 relabelling classes with the counterterm graphs (`card_Id`). The other 38 are:
  * 24 with one level-`0` counterterm on the loop, a `gaugeCt` or a `fermionCt`, and one photon
    inside;
  * 8 with two level-`0` counterterms on the loop and no photon inside;
  * the 6 graphs `IsDressedLoopInsertion`: a loop with one level-`1` electron counterterm, or a
    level-`2` `photonCt` alone.

None of these graphs has a `photonCt` of level `0` or `1`. The last 6 also carry the subtractions of
group I(c); their counterterms are split between the two groups (`IsQuenchedVPShareOnShell`). -/
def IsSetId (C : Contraction 1 1 κ) (g : Graded.Grading κ) : Prop :=
  ∃ s x y t : Wick.PhotonSlot κ,
    OnOpenLine C s.1 ∧ C.1.2 (.inr s) = .inr x ∧
    IsVPElement C g 3 x y ∧
    C.1.2 (.inr y) = .inr t ∧ OnOpenLine C t.1 ∧
    ∀ w : Fin N, OnOpenLine C w ∨ SameElement C x.1 w

end QED.FourLoop

end
