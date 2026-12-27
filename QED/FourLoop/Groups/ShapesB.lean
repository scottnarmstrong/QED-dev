/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.Shapes
public import QED.Frozen.FourLoop.IsVPElement

/-!
# The shapes of the four-loop group II(b) and of its counterterm insertions

Predicates on a contraction of `⟨Ψ(x) Ψ̄(y) A(z)⟩` and the levels of its counterterm vertices, built
on `IsVPElement` like the shapes of the groups I(b), II(a) and II(c). The name of the group is that
of Aoyama, Hayakawa, Kinoshita, Nio, arXiv:1205.5368, Table I.
-/

@[expose] public section

open QED.WickModel (Contraction)

namespace QED.FourLoop

variable {N : ℕ} {κ : Fin N → Wick.VertexKind}

/-- **Group II(b): one second-order vacuum-polarization element on each of the two internal photons
of the two-loop open-line vertex, with the counterterm graphs.** There are photon fields
`s, x, y, t` and `s', x', y', t'` with:
* **the first photon line** leaves the open line at `s`, contracted with `x`, and comes back to it
  at `t`, contracted with `y`; the second one does the same with `s', x', y', t'`;
* **the elements** between `x` and `y` and between `x'` and `y'` are two different elements of
  order `e²`, each a one-loop bubble or a level-`0` `photonCt`;
* **no other vertex**: every vertex is on the open line or in one of the two elements.

At total graded order `9` the open line has order `5`. It carries five photon fields, the four
fields `s, t, s', t'` and the external one, so with the 1PI filter it is the two-loop vertex without
closed loop, with five `gauge` vertices and no electron counterterm. The predicate then selects:
* 6 diagrams with nine `gauge` vertices: the six two-loop vertices (ladder, crossed, two corner,
  two self-energy graphs), a bubble on each of the two photons;
* with the counterterm graphs 54 = 6 · 3 · 3 relabelling classes: on each photon the bubble, or the
  level-`0` `photonCt` with its two field pairings.

Not selected: two second-order elements on the same photon (II(c)), one fourth-order element
(II(a)), and the graphs that subtract a vertex or self-energy subgraph with one of the two elements
inside. The last ones have one element and a level-`1` electron counterterm; they are
`IsLevelOneVPInsertion`. -/
def IsSetIIb (C : Contraction 1 1 κ) (g : Graded.Grading κ) : Prop :=
  ∃ s x y t s' x' y' t' : Wick.PhotonSlot κ,
    OnOpenLine C s.1 ∧ C.1.2 (.inr s) = .inr x ∧
    IsVPElement C g 1 x y ∧
    C.1.2 (.inr y) = .inr t ∧ OnOpenLine C t.1 ∧
    OnOpenLine C s'.1 ∧ C.1.2 (.inr s') = .inr x' ∧ ¬ SameElement C x.1 x'.1 ∧
    IsVPElement C g 1 x' y' ∧
    C.1.2 (.inr y') = .inr t' ∧ OnOpenLine C t'.1 ∧
    ∀ v : Fin N, OnOpenLine C v ∨ SameElement C x.1 v ∨ SameElement C x'.1 v

/-- **The one-loop vertex with one second-order vacuum-polarization element on its photon and one
level-`1` electron counterterm**:
* there are photon fields `s, x, y, t` as in `IsSetIIa`, with an element of order `e²` (the one-loop
  bubble or a level-`0` `photonCt`) between `x` and `y`, and every vertex is on the open line or in
  this element;
* there is exactly one counterterm vertex `t₀` on the open line, and it has level `1`.

A level-`1` counterterm has the order of a two-loop subgraph: `e⁵` for a `gaugeCt`, `e⁴` for a
`fermionCt`. So at total graded order `9` the open line has two or three `gauge` vertices besides
`t₀`, and with the 1PI filter the predicate selects 15 = 5 · 3 relabelling classes
(`card_levelOneVPInsertion`):
* five places of `t₀`: a `gaugeCt` at the vertex of the external photon or at one of the two ends of
  the internal photon, or a `fermionCt` on one of the two inner electron lines;
* three forms of the element: the bubble, or the `photonCt` with its two field pairings.

The 15 graphs have the label III in the list of all graphs. Not selected: the other graphs of group
III, whose electron counterterms, if any, have level `0`; and all graphs without a second-order
element on the photon, among them `IsLevelTwoInsertion`. -/
def IsLevelOneVPInsertion (C : Contraction 1 1 κ) (g : Graded.Grading κ) : Prop :=
  (∃ s x y t : Wick.PhotonSlot κ,
    OnOpenLine C s.1 ∧ C.1.2 (.inr s) = .inr x ∧
    IsVPElement C g 1 x y ∧
    C.1.2 (.inr y) = .inr t ∧ OnOpenLine C t.1 ∧
    ∀ v : Fin N, OnOpenLine C v ∨ SameElement C x.1 v) ∧
  ∃ t₀ : Graded.CtVertex κ, OnOpenLine C t₀.1 ∧ g t₀ = 1 ∧
    ∀ t : Graded.CtVertex κ, OnOpenLine C t.1 → t = t₀

end QED.FourLoop

end
