/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.Shapes
public import QED.Frozen.FourLoop.IsVPElement
public import QED.Frozen.FourLoop.IsLevelTwoInsertion

/-!
# The shapes of the four-loop group III and of its counterterm insertions

Predicates on a contraction of `⟨Ψ(x) Ψ̄(y) A(z)⟩` and the levels of its counterterm vertices, built
on `IsVPElement`, `OnOpenLine` and `SameElement` like the shapes of the other groups. The group is
defined in Kinoshita, Nio, arXiv:hep-ph/0507249, section V; its name is also used in Aoyama,
Hayakawa, Kinoshita, Nio, arXiv:1205.5368, Table I.
-/

@[expose] public section

open QED.WickModel (Contraction)

namespace QED.FourLoop

variable {N : ℕ} {κ : Fin N → Wick.VertexKind}

/-- **Group III: the three-loop open-line vertex with one second-order vacuum-polarization element
on one of its three photons, with the counterterm graphs.** There are photon fields `s, x, y, t`
with:
* **the dressed photon** leaves the open line at `s`, contracted with `x`, and comes back to it at
  `t`, contracted with `y`;
* **the element** between `x` and `y` has order `e²`: it is a one-loop bubble or a level-`0`
  `photonCt`;
* **no other vertex**: every vertex is on the open line or in this element.

At total graded order `9` the open line has order `7`. With the 1PI filter the predicate selects
(`card_III`):
* 150 diagrams with nine `gauge` vertices: the 50 three-loop vertices without closed electron loop,
  a bubble on one of their three photons;
* with the counterterm graphs 825 = 275 · 3 relabelling classes: 275 pairs of an open-line graph of
  order `e⁷`, which may have electron counterterms, and one of its photons; and three forms of the
  element, the bubble or the `photonCt` with its two field pairings.

Among them are the 15 graphs `IsLevelOneVPInsertion`, with an electron counterterm of level `1`;
part of this counterterm belongs to group II(b). All other electron counterterms have level `0`.

Not selected: two second-order elements (II(b), II(c)), one element of higher order (II(a), I(c),
I(d)), light-by-light loops (IV), and the graphs that subtract a vertex or self-energy subgraph with
the element inside. The last ones have no element left; they are among the open-line graphs
`IsOpenLevelOneInsertion` and `IsLevelTwoInsertion`. -/
def IsSetIII (C : Contraction 1 1 κ) (g : Graded.Grading κ) : Prop :=
  ∃ s x y t : Wick.PhotonSlot κ,
    OnOpenLine C s.1 ∧ C.1.2 (.inr s) = .inr x ∧
    IsVPElement C g 1 x y ∧
    C.1.2 (.inr y) = .inr t ∧ OnOpenLine C t.1 ∧
    ∀ v : Fin N, OnOpenLine C v ∨ SameElement C x.1 v

/-- **The open-line graphs with an electron counterterm of level `1`**: every vertex is on the open
line, and some counterterm vertex has level `1`.

A level-`1` counterterm has the order of a two-loop subgraph: `e⁵` for a `gaugeCt`, `e⁴` for a
`fermionCt`. At total graded order `9`, with the 1PI filter, exactly one counterterm vertex has
level `1` (`IsOpenLevelOneInsertion.unique`) and the predicate selects 78 relabelling classes
(`card_openLevelOneInsertion`):
* 54 with no other counterterm: the two-loop vertex with one level-`1` counterterm in it;
* 24 with one more counterterm, of level `0`: the one-loop vertex with both in it.

The counterterm subtracts the two-loop subgraphs. Such a subgraph has no closed loop, or it is a
one-loop subgraph with a second-order vacuum polarization on its photon, or it is one of the two
vertex subgraphs of order `e⁵` with the external photon on a closed loop of three vertices. The two
of the last kind differ by the direction of the loop and cancel each other (Furry's theorem). The
part of the counterterm for the second kind belongs to group III, the rest to the open-line
group V. -/
def IsOpenLevelOneInsertion (C : Contraction 1 1 κ) (g : Graded.Grading κ) : Prop :=
  ThreeLoop.IsOpenLineOnly C ∧ ∃ t : Graded.CtVertex κ, g t = 1

/-- **The counterterm insertions of group III**: the open-line graphs with an electron counterterm
of level `1` or of level `2`. At total graded order `9`, with the 1PI filter, these are the
78 graphs `IsOpenLevelOneInsertion` and the 5 graphs `IsLevelTwoInsertion`, and no graph is in both
sets (`isDressedLineInsertion_iff`, `not_openLevelOne_and_levelTwo`).

One more open-line graph has a counterterm of level above `0`: the graph with the single vertex
`gaugeCt` of level `3`. It is proportional to `γ^μ`, is not selected, and stays in group V. -/
def IsDressedLineInsertion (C : Contraction 1 1 κ) (g : Graded.Grading κ) : Prop :=
  ThreeLoop.IsOpenLineOnly C ∧ ∃ t : Graded.CtVertex κ, g t = 1 ∨ g t = 2

end QED.FourLoop

end
