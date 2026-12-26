/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.WickModel.Contraction
public import QED.Frozen.Graded.Grading
public import QED.Frozen.Wick.VertexKindOrder

/-!
# The shapes of the four-loop groups I(b), II(a) and II(c)

Predicates on a contraction of `⟨Ψ(x) Ψ̄(y) A(z)⟩` and the levels of its counterterm vertices. They
speak only of the open line, the closed fermion loops, the photon lines and the order in `e`.
The groups are those of Aoyama, Hayakawa, Kinoshita, Nio, arXiv:1205.5368, Table I.
-/

@[expose] public section

open QED.WickModel (Contraction)

namespace QED.FourLoop

variable {N : ℕ} {κ : Fin N → Wick.VertexKind}

/-- The order in `e` of the vertex `t`: `1` for `gauge`, `3 + 2k` for a `gaugeCt` of level `k`, and
`2 + 2k` for a `fermionCt` or `photonCt` of level `k`. The sum over all vertices is
`Graded.gradedOrder κ g`. -/
def vertexOrder (g : Graded.Grading κ) (t : Fin N) : ℕ :=
  (κ t).order + if h : κ t ≠ .gauge then 2 * g ⟨t, h⟩ else 0

/-- The vertex `t` is **on the open line**: it is a fermion vertex on the cycle of the fermion
pairing through the external field `Ψ(x)`. -/
def OnOpenLine (C : Contraction 1 1 κ) (t : Fin N) : Prop :=
  ∃ v : Wick.FermionVertex κ, v.1 = t ∧ (C.1.1).SameCycle (.inl 0) (.inr v)

/-- The vertices `s` and `t` are **in the same element**: they are equal, or they are two fermion
vertices on one fermion line. So the element of a vertex off the open line is its closed fermion
loop, and the element of a `photonCt` vertex is this vertex alone. -/
def SameElement (C : Contraction 1 1 κ) (s t : Fin N) : Prop :=
  t = s ∨ ∃ v w : Wick.FermionVertex κ, v.1 = s ∧ w.1 = t ∧ (C.1.1).SameCycle (.inr v) (.inr w)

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

/-- **Group I(b): one second-order and one fourth-order vacuum-polarization element in a chain on
the photon of the one-loop vertex, with the counterterm graphs.** The shape is that of `IsSetIIc`,
with an element of order `e²` between `x` and `y` and one of order `e⁴` between `x'` and `y'`. The
fields `s` and `t` can be at either end of the open line, so both orders of the elements are
included.

At total graded order `9` the open line has order `3`, so with the 1PI filter it is the one-loop
vertex with three `gauge` vertices, the external photon at the middle one. The predicate then
selects:
* 6 diagrams with nine `gauge` vertices: the one-loop bubble and one of the three two-loop
  bubbles, in either order;
* with the counterterm graphs 54 = 2 · 3 · 9 relabelling classes: two orders, 3 forms of the
  second-order element (the bubble, and the level-`0` `photonCt` with its two field pairings) and
  the 9 forms of the fourth-order element listed in `IsSetIIa`.

Not selected: three second-order elements (I(a), `VPChain.IsVPChain 3`), one element of order `e⁶`
(I(c), I(d)), and the graphs in which every vertex is on the open line, among them all with a
level-`2` or level-`3` `gaugeCt` or `fermionCt` there (group V). -/
def IsSetIb (C : Contraction 1 1 κ) (g : Graded.Grading κ) : Prop :=
  ∃ s x y x' y' t : Wick.PhotonSlot κ,
    OnOpenLine C s.1 ∧ C.1.2 (.inr s) = .inr x ∧
    IsVPElement C g 1 x y ∧
    C.1.2 (.inr y) = .inr x' ∧ ¬ SameElement C x.1 x'.1 ∧
    IsVPElement C g 2 x' y' ∧
    C.1.2 (.inr y') = .inr t ∧ OnOpenLine C t.1 ∧
    ∀ v : Fin N, OnOpenLine C v ∨ SameElement C x.1 v ∨ SameElement C x'.1 v

end QED.FourLoop

end
