/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.FourLoop.OnOpenLine
public import QED.Frozen.FourLoop.SameElement
public import QED.Frozen.FourLoop.VertexOrder

@[expose] public section

open QED.WickModel (Contraction)

namespace QED.FourLoop

variable {N : ℕ} {κ : Fin N → Wick.VertexKind}

open scoped Classical in
/-- **A vacuum-polarization element of order `e^{2k}` with one fermion loop, or its photon
counterterm, between the photon fields `x` and `y`**:
* the vertex of `x` is not on the open line, so its element is a closed fermion loop or a single
  `photonCt` vertex;
* `x` and `y` are two different photon fields of this element;
* they are its only connection to the rest of the graph: every other photon field of the element is
  contracted with a photon field of the same element;
* the orders in `e` of the vertices of the element add up to `2k`.

For `k = 1` these are the one-loop bubble (two `gauge` vertices) and the level-`0` `photonCt`. For
`k = 2` they are the three two-loop bubbles (four `gauge` vertices, those without `x`, `y` joined by
an internal photon), their four level-`0` counterterm graphs (two `gauge` vertices and one
`fermionCt` on either line; one `gauge` vertex and one `gaugeCt`, which carries `x` or `y`), and the
level-`1` `photonCt`. -/
def IsVPElement (C : Contraction 1 1 κ) (g : Graded.Grading κ) (k : ℕ)
    (x y : Wick.PhotonSlot κ) : Prop :=
  ¬ OnOpenLine C x.1 ∧ x ≠ y ∧ SameElement C x.1 y.1 ∧
    (∀ z : Wick.PhotonSlot κ, SameElement C x.1 z.1 → z ≠ x → z ≠ y →
      ∃ z' : Wick.PhotonSlot κ, C.1.2 (.inr z) = .inr z' ∧ SameElement C x.1 z'.1) ∧
    ∑ t ∈ Finset.univ.filter (SameElement C x.1), vertexOrder g t = 2 * k

end QED.FourLoop

end
