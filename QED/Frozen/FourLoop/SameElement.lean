/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.WickModel.Contraction

@[expose] public section

open QED.WickModel (Contraction)

namespace QED.FourLoop

variable {N : ℕ} {κ : Fin N → Wick.VertexKind}

/-- The vertices `s` and `t` are **in the same element**: they are equal, or they are two fermion
vertices on one fermion line. So the element of a vertex off the open line is its closed fermion
loop, and the element of a `photonCt` vertex is this vertex alone. -/
def SameElement (C : Contraction 1 1 κ) (s t : Fin N) : Prop :=
  t = s ∨ ∃ v w : Wick.FermionVertex κ, v.1 = s ∧ w.1 = t ∧ (C.1.1).SameCycle (.inr v) (.inr w)

end QED.FourLoop

end
