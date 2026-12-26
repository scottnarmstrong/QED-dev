/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.Graded.Grading
public import QED.Frozen.ThreeLoop.IsOpenLineOnly

/-!
# The one-loop vertex with one level-two electron counterterm

These graphs subtract the three-loop subgraphs of the groups II(a) and II(c). They play the role
that the one-loop vertex with one level-`1` counterterm has in the three-loop set (c)
(`QED.ThreeLoop.IsSetC`, third clause).
-/

@[expose] public section

open QED.WickModel (Contraction)

namespace QED.FourLoop

/-- **The one-loop vertex with one level-`2` electron counterterm**:
* every vertex is on the open line: there is no closed fermion loop and no `photonCt` vertex;
* there is exactly one counterterm vertex `t₀`, and it has level `2`.

A level-`2` counterterm has the order of a three-loop subgraph: `e⁷` for a `gaugeCt`, `e⁶` for a
`fermionCt`. So at total graded order `9` the other vertices are two or three `gauge` vertices, and
with the 1PI filter the predicate selects five graphs (`card_levelTwoInsertion`):
* `gaugeCt` at the vertex of the external photon, or at one of the two ends of the internal photon
  (three graphs with two `gauge` vertices);
* `fermionCt` on one of the two inner electron lines, before or after the external photon (two
  graphs with three `gauge` vertices).

Not selected: a level-`2` counterterm on an external leg (not 1PI), the counterterms of lower level,
and the tree graph of the level-`3` `gaugeCt`. -/
def IsLevelTwoInsertion {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ)
    (g : Graded.Grading κ) : Prop :=
  ThreeLoop.IsOpenLineOnly C ∧
    ∃ t₀ : Graded.CtVertex κ, g t₀ = 2 ∧ ∀ t : Graded.CtVertex κ, t = t₀

end QED.FourLoop

end
