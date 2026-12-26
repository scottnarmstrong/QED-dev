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

/-- The vertex `t` is **on the open line**: it is a fermion vertex on the cycle of the fermion
pairing through the external field `Ψ(x)`. -/
def OnOpenLine (C : Contraction 1 1 κ) (t : Fin N) : Prop :=
  ∃ v : Wick.FermionVertex κ, v.1 = t ∧ (C.1.1).SameCycle (.inl 0) (.inr v)

end QED.FourLoop

end
