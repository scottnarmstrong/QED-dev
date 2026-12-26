/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.FourLoop.IsVPElement

@[expose] public section

open QED.WickModel (Contraction)

namespace QED.FourLoop

variable {N : ℕ} {κ : Fin N → Wick.VertexKind}

/-- **Group II(a): one fourth-order vacuum-polarization element on one internal photon of the
two-loop open-line vertex, with the counterterm graphs.** There are photon fields `s, x, y, t`
with:
* **the photon line** leaves the open line at `s`, contracted with `x`, and comes back to it at
  `t`, contracted with `y`;
* **the element** between `x` and `y` is one vacuum-polarization element of order `e⁴`;
* **no other vertex**: every vertex is on the open line or in the element.

At total graded order `9` the open line has order `5`, so with the 1PI filter it is the two-loop
vertex without closed loop or a counterterm graph of it. The predicate then selects:
* 36 diagrams with nine `gauge` vertices: the six two-loop vertices (ladder, crossed, two corner,
  two self-energy graphs), the element on either of the two photons, and one of the three two-loop
  bubbles;
* with the counterterm graphs 153 = 17 · 9 relabelling classes. The open line with its marked
  photon has 17 forms: the 12 above, and the one-loop vertex with one level-`0` counterterm (a
  `fermionCt` on either inner line or a `gaugeCt` at one of the three vertices). The element has 9
  forms: the three two-loop bubbles, their four level-`0` counterterm graphs, and the level-`1`
  `photonCt` with its two field pairings.

Not selected: two second-order elements (II(b) on different photons, II(c) on one photon); a
fourth-order loop with more than two photons to the open line or with the external photon (group
IV); the open-line graphs with a level-`2` counterterm. The last ones have no element, so they are
in group V (`ThreeLoop.IsOpenLineOnly`), also those that subtract a subgraph with the element
inside. The part of V that is assigned to II(a) is a separate statement about counterterm
shares. -/
def IsSetIIa (C : Contraction 1 1 κ) (g : Graded.Grading κ) : Prop :=
  ∃ s x y t : Wick.PhotonSlot κ,
    OnOpenLine C s.1 ∧ C.1.2 (.inr s) = .inr x ∧
    IsVPElement C g 2 x y ∧
    C.1.2 (.inr y) = .inr t ∧ OnOpenLine C t.1 ∧
    ∀ v : Fin N, OnOpenLine C v ∨ SameElement C x.1 v

end QED.FourLoop

end
