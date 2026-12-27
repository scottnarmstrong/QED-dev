/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.Shapes
public import QED.Frozen.FourLoop.IsVPElement

/-!
# The shapes of the four-loop group I(c) and of its counterterm insertions

Predicates on a contraction of `⟨Ψ(x) Ψ̄(y) A(z)⟩` and the levels of its counterterm vertices, built
on `IsVPElement`, `OnOpenLine` and `SameElement` like the shapes of the other groups. The group is
defined in Kinoshita, Nio, arXiv:hep-ph/0507249, section III; its name is also used in Aoyama,
Hayakawa, Kinoshita, Nio, arXiv:1205.5368, Table I.
-/

@[expose] public section

open QED.WickModel (Contraction)

namespace QED.FourLoop

variable {N : ℕ} {κ : Fin N → Wick.VertexKind}

/-- **Group I(c): the fourth-order vacuum polarization on the photon of the one-loop vertex, with a
second-order vacuum-polarization element on its internal photon.** There are photon fields
`s, x, y, t` and `u, u', v', v` with:
* **the outer photon** leaves the open line at `s`, contracted with `x`, and comes back to it at
  `t`, contracted with `y`;
* **the outer element**: `x` and `y` are different fields of one element that is not on the open
  line;
* **the inner photon** leaves this element at `u`, contracted with `u'`, and comes back to it at
  `v`, contracted with `v'`; these are all photon fields of the outer element: `x, y, u, v`;
* **the inner element** between `u'` and `v'` is another element, of order `e²`: a one-loop bubble
  or a level-`0` `photonCt`;
* **no other vertex**: every vertex is on the open line or in one of the two elements.

The predicate fixes the order of the inner element only. The orders of the outer element and of the
open line follow from the total order: at total graded order `9`, with the 1PI filter, the open line
is the one-loop vertex with three `gauge` vertices and the outer element is a closed loop of four
`gauge` vertices. The predicate then selects:
* 3 diagrams with nine `gauge` vertices: the inner photon with its bubble inside the outer loop as a
  self-energy on either line, or across;
* with the counterterm graphs of the inner element 9 = 3 · 3 relabelling classes: the bubble, or the
  level-`0` `photonCt` with its two field pairings.

Not selected: the graphs that subtract the electron self-energy or vertex with the inner element
inside, and the overall photon counterterm. These have no inner element; they are
`IsDressedLoopInsertion`, and the same graphs also carry the subtractions of group I(d). -/
def IsSetIc (C : Contraction 1 1 κ) (g : Graded.Grading κ) : Prop :=
  ∃ s x y t u u' v' v : Wick.PhotonSlot κ,
    OnOpenLine C s.1 ∧ C.1.2 (.inr s) = .inr x ∧ ¬ OnOpenLine C x.1 ∧ x ≠ y ∧
    SameElement C x.1 y.1 ∧ C.1.2 (.inr y) = .inr t ∧ OnOpenLine C t.1 ∧
    SameElement C x.1 u.1 ∧ C.1.2 (.inr u) = .inr u' ∧ ¬ SameElement C x.1 u'.1 ∧
    IsVPElement C g 1 u' v' ∧ C.1.2 (.inr v') = .inr v ∧ SameElement C x.1 v.1 ∧
    (∀ z : Wick.PhotonSlot κ, SameElement C x.1 z.1 → z = x ∨ z = y ∨ z = u ∨ z = v) ∧
    ∀ w : Fin N, OnOpenLine C w ∨ SameElement C x.1 w ∨ SameElement C u'.1 w

/-- **The one-loop vertex with one element of order `e⁶` on its photon that contains a counterterm
of level at least `1`**: there are photon fields `s, x, y, t` as in `IsSetIIa`, with an element of
order `e⁶` between `x` and `y`; every vertex is on the open line or in this element; and a
counterterm vertex `t₀` of the element has level at least `1`.

At total graded order `9`, with the 1PI filter, the order leaves 6 relabelling classes
(`card_dressedLoopInsertion`):
* a closed loop of two `gauge` vertices and one level-`1` `fermionCt` on either line;
* a closed loop of one `gauge` vertex and one level-`1` `gaugeCt`, which carries `x` or `y`;
* one level-`2` `photonCt` with its two field pairings.

**The same six graphs carry the subtractions of two groups**: I(c), and I(d), in which the photon of
the one-loop vertex carries the sixth-order vacuum polarization with a single closed electron loop.
The counterterms of these graphs are split between the two. Group I(c) takes the graphs with its
share of the level-`1` electron counterterms and of the level-`2` photon counterterm
(`IsDressedVPShareOnShell`), and group I(d) takes them with the rest. Not selected: the graphs of
the two groups in which every counterterm has level `0`. -/
def IsDressedLoopInsertion (C : Contraction 1 1 κ) (g : Graded.Grading κ) : Prop :=
  ∃ s x y t : Wick.PhotonSlot κ,
    OnOpenLine C s.1 ∧ C.1.2 (.inr s) = .inr x ∧
    IsVPElement C g 3 x y ∧
    C.1.2 (.inr y) = .inr t ∧ OnOpenLine C t.1 ∧
    (∀ w : Fin N, OnOpenLine C w ∨ SameElement C x.1 w) ∧
    ∃ t₀ : Graded.CtVertex κ, SameElement C x.1 t₀.1 ∧ 1 ≤ g t₀

end QED.FourLoop

end
