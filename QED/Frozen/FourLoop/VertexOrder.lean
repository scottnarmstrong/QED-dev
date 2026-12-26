/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.Graded.Grading
public import QED.Frozen.Wick.VertexKindOrder

@[expose] public section

namespace QED.FourLoop

variable {N : ℕ} {κ : Fin N → Wick.VertexKind}

/-- The order in `e` of the vertex `t`: `1` for `gauge`, `3 + 2k` for a `gaugeCt` of level `k`, and
`2 + 2k` for a `fermionCt` or `photonCt` of level `k`. The sum over all vertices is
`Graded.gradedOrder κ g`. -/
def vertexOrder (g : Graded.Grading κ) (t : Fin N) : ℕ :=
  (κ t).order + if h : κ t ≠ .gauge then 2 * g ⟨t, h⟩ else 0

end QED.FourLoop

end
