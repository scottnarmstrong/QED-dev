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
