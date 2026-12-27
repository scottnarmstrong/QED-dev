/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.Shapes
public import QED.Frozen.FourLoop.IsVPElement

/-!
# The shapes of the four light-by-light groups IV(a), IV(b), IV(c), IV(d)

Predicates on a contraction of `⟨Ψ(x) Ψ̄(y) A(z)⟩` and the levels of its counterterm vertices, built
on `OnOpenLine`, `SameElement`, `vertexOrder` and `IsVPElement` like the shapes of the groups I(b)
and II. The names of the groups are those of Kinoshita, Nio, arXiv:hep-ph/0507249, Section VI, and
of Aoyama, Hayakawa, Kinoshita, Nio, arXiv:1205.5368, Table I.
-/

@[expose] public section

open QED.WickModel (Contraction)

namespace QED.FourLoop

variable {N : ℕ} {κ : Fin N → Wick.VertexKind}

open scoped Classical in
/-- The order in `e` of the element of the vertex `v`: the sum of the orders of its vertices. -/
noncomputable def elementOrder (C : Contraction 1 1 κ) (g : Graded.Grading κ) (v : Fin N) : ℕ :=
  ∑ t ∈ Finset.univ.filter (SameElement C v), vertexOrder g t

/-- **Group IV(a): one second-order vacuum-polarization element on one of the three internal photons
of the three-loop light-by-light vertex, with the counterterm graphs.** There are photon fields `r`,
`s, x, y, t`, `s₁, t₁`, `s₂, t₂` with:
* **the loop**: the external photon is contracted with `r`, which is not on the open line. The
  element of `r` is a closed fermion loop, because it has the four different photon fields `r`, `t`,
  `t₁`, `t₂`, while a vertex on no fermion line is a `photonCt`, which has only two;
* **the photon with the insertion** leaves the open line at `s`, contracted with `x`; between `x`
  and `y` is an element of order `e²`, the one-loop bubble or a level-`0` `photonCt`, which is not
  the loop of `r`; and `y` is contracted with `t`, on the loop of `r`;
* **the two other photons** join `s₁` and `s₂` on the open line directly to `t₁` and `t₂` on the
  loop of `r`; the fields `s, s₁, s₂` are different;
* **no other vertex**: every vertex is on the open line, on the loop of `r`, or in the element.

At total graded order `9` the open line has order `3` and the loop order `4`, so both have only
`gauge` vertices, and the fields above are all photon fields of the graph
(`IsSetIVa.orders`). The graph is then a three-loop light-by-light vertex `ThreeLoop.IsSetD` with
the element inserted in one of its three photon lines. The predicate selects:
* 18 = 6 · 3 diagrams with nine `gauge` vertices: the six orders in which the loop meets the
  photons, and the photon that carries the bubble;
* with the counterterm graphs 54 = 18 · 3 relabelling classes: the element is the bubble, or the
  level-`0` `photonCt` with its two field pairings.

Not selected: an internal photon or a counterterm in the loop (IV(b)), an internal photon or a
counterterm on the open line (IV(c)), a light-by-light loop with the external photon on the open
line (IV(d)). -/
def IsSetIVa (C : Contraction 1 1 κ) (g : Graded.Grading κ) : Prop :=
  ∃ r s x y t s₁ t₁ s₂ t₂ : Wick.PhotonSlot κ,
    C.1.2 (.inl 0) = .inr r ∧ ¬ OnOpenLine C r.1 ∧
    OnOpenLine C s.1 ∧ C.1.2 (.inr s) = .inr x ∧ ¬ SameElement C r.1 x.1 ∧
    IsVPElement C g 1 x y ∧
    C.1.2 (.inr y) = .inr t ∧ SameElement C r.1 t.1 ∧
    s₁ ≠ s ∧ OnOpenLine C s₁.1 ∧ C.1.2 (.inr s₁) = .inr t₁ ∧ SameElement C r.1 t₁.1 ∧
    s₂ ≠ s ∧ s₂ ≠ s₁ ∧ OnOpenLine C s₂.1 ∧ C.1.2 (.inr s₂) = .inr t₂ ∧ SameElement C r.1 t₂.1 ∧
    ∀ v : Fin N, OnOpenLine C v ∨ SameElement C r.1 v ∨ SameElement C x.1 v

/-- **A light-by-light vertex with a loop of order `e^k` and no other element.** There are photon
fields `r`, `s₁, t₁`, `s₂, t₂`, `s₃, t₃` with:
* the external photon is contracted with `r`, on a closed fermion loop;
* three photon lines join three different fields `s₁, s₂, s₃` of the open line directly to
  `t₁, t₂, t₃` on the loop of `r`;
* the orders in `e` of the vertices of the loop add up to `k`;
* every vertex is on the open line or on the loop of `r`. -/
def IsLightByLightVertex (k : ℕ) (C : Contraction 1 1 κ) (g : Graded.Grading κ) : Prop :=
  ∃ r s₁ t₁ s₂ t₂ s₃ t₃ : Wick.PhotonSlot κ,
    C.1.2 (.inl 0) = .inr r ∧ ¬ OnOpenLine C r.1 ∧
    OnOpenLine C s₁.1 ∧ C.1.2 (.inr s₁) = .inr t₁ ∧ SameElement C r.1 t₁.1 ∧
    s₂ ≠ s₁ ∧ OnOpenLine C s₂.1 ∧ C.1.2 (.inr s₂) = .inr t₂ ∧ SameElement C r.1 t₂.1 ∧
    s₃ ≠ s₁ ∧ s₃ ≠ s₂ ∧ OnOpenLine C s₃.1 ∧ C.1.2 (.inr s₃) = .inr t₃ ∧
      SameElement C r.1 t₃.1 ∧
    elementOrder C g r.1 = k ∧
    ∀ v : Fin N, OnOpenLine C v ∨ SameElement C r.1 v

/-- **Group IV(b): the three-loop light-by-light vertex with a second-order correction inside the
loop, with the counterterm graphs.** The loop has order `e⁶`. At total graded order `9` the open
line has three `gauge` vertices, and the loop is one of the following: a loop with six `gauge`
vertices and one internal photon, or with four `gauge` vertices and one level-`0` `fermionCt`, or
with three `gauge` vertices and one level-`0` `gaugeCt`. At this order the predicate selects 60
one-particle-irreducible diagrams, and 108 with the counterterm graphs (`card_IVb`). -/
def IsSetIVb (C : Contraction 1 1 κ) (g : Graded.Grading κ) : Prop := IsLightByLightVertex 6 C g

/-- **Group IV(c): the three-loop light-by-light vertex with a second-order correction on the open
line, with the counterterm graphs.** The loop has order `e⁴`, so it has four `gauge` vertices. At
total graded order `9` the open line has order `5`: besides the three vertices of the loop photons
it carries an internal photon, or a level-`0` electron counterterm. At this order the predicate
selects 48 one-particle-irreducible diagrams, and 78 with the counterterm graphs (`card_IVc`).

In 6 of the diagrams the two ends of the internal photon enclose all three loop photons on the open
line, so that the diagram contains a three-loop light-by-light vertex subgraph. The graphs with a
level-`2` `gaugeCt` at the external vertex of a one-loop vertex, which take part in the subtraction
of this subgraph, have no closed loop. They belong to group V and are not selected by this
predicate. -/
def IsSetIVc (C : Contraction 1 1 κ) (g : Graded.Grading κ) : Prop := IsLightByLightVertex 4 C g

/-- **Group IV(d): a light-by-light loop inside the open line.** There are photon fields `r`,
`s₁, t₁`, …, `s₄, t₄` with:
* the external photon is contracted with `r`, on the open line;
* four photon lines join four different fields `s₁, …, s₄` of the open line directly to
  `t₁, …, t₄` on one closed fermion loop of order `e⁴`;
* every vertex is on the open line or on this loop.

At total graded order `9` the loop has four `gauge` vertices and the open line has five, so there
are no counterterm vertices. The predicate selects 18 one-particle-irreducible diagrams
(`card_IVd`).

In 12 of them three neighbouring loop photons and the loop form a three-loop light-by-light vertex
subgraph. The graphs with a level-`2` `gaugeCt` at one of the two internal vertices of a one-loop
vertex, which take part in the subtraction of these subgraphs, have no closed loop. They belong to
group V and are not selected by this predicate. -/
def IsSetIVd (C : Contraction 1 1 κ) (g : Graded.Grading κ) : Prop :=
  ∃ r s₁ t₁ s₂ t₂ s₃ t₃ s₄ t₄ : Wick.PhotonSlot κ,
    C.1.2 (.inl 0) = .inr r ∧ OnOpenLine C r.1 ∧
    OnOpenLine C s₁.1 ∧ C.1.2 (.inr s₁) = .inr t₁ ∧ ¬ OnOpenLine C t₁.1 ∧
    s₂ ≠ s₁ ∧ OnOpenLine C s₂.1 ∧ C.1.2 (.inr s₂) = .inr t₂ ∧ SameElement C t₁.1 t₂.1 ∧
    s₃ ≠ s₁ ∧ s₃ ≠ s₂ ∧ OnOpenLine C s₃.1 ∧ C.1.2 (.inr s₃) = .inr t₃ ∧
      SameElement C t₁.1 t₃.1 ∧
    s₄ ≠ s₁ ∧ s₄ ≠ s₂ ∧ s₄ ≠ s₃ ∧ OnOpenLine C s₄.1 ∧ C.1.2 (.inr s₄) = .inr t₄ ∧
      SameElement C t₁.1 t₄.1 ∧
    elementOrder C g t₁.1 = 4 ∧
    ∀ v : Fin N, OnOpenLine C v ∨ SameElement C t₁.1 v

end QED.FourLoop

end
