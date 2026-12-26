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

/-- **Group II(c): two second-order vacuum-polarization elements in a chain on the same internal
photon of the two-loop open-line vertex, with the counterterm graphs.** There are photon fields
`s, x, y, x', y', t` with:
* **the photon line** leaves the open line at `s`, contracted with `x`; `y` is contracted with
  `x'`; and `y'` is contracted with `t`, on the open line again;
* **the elements** between `x` and `y` and between `x'` and `y'` are two different elements of
  order `e²`, each a one-loop bubble or a level-`0` `photonCt`;
* **no other vertex**: every vertex is on the open line or in one of the two elements.

At total graded order `9` the open line has order `5`, so with the 1PI filter it is the two-loop
vertex without closed loop or a counterterm graph of it. The predicate then selects:
* 12 diagrams with nine `gauge` vertices: the six two-loop vertices, the chain of two bubbles on
  either of the two photons;
* with the counterterm graphs 153 = 17 · 9 relabelling classes: the 17 forms of the open line with
  its marked photon as in `IsSetIIa`, and 9 forms of the chain (bubble–bubble, two
  bubble–`photonCt`, two `photonCt`–bubble, four `photonCt`–`photonCt`, counted with their field
  pairings).

Not selected: the two elements on different photons (II(b)), and the open-line graphs with a
level-`2` counterterm, which are in group V as for `IsSetIIa`; the part of V that is assigned to
II(c) is a separate statement about counterterm shares. -/
def IsSetIIc (C : Contraction 1 1 κ) (g : Graded.Grading κ) : Prop :=
  ∃ s x y x' y' t : Wick.PhotonSlot κ,
    OnOpenLine C s.1 ∧ C.1.2 (.inr s) = .inr x ∧
    IsVPElement C g 1 x y ∧
    C.1.2 (.inr y) = .inr x' ∧ ¬ SameElement C x.1 x'.1 ∧
    IsVPElement C g 1 x' y' ∧
    C.1.2 (.inr y') = .inr t ∧ OnOpenLine C t.1 ∧
    ∀ v : Fin N, OnOpenLine C v ∨ SameElement C x.1 v ∨ SameElement C x'.1 v

end QED.FourLoop

end
