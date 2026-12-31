/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.FourLoop.MuonTau.IsGroupLimit

@[expose] public section

open QED.WickModel (Params)

namespace QED.FourLoop.MuonTau

/-- At least one muon and at least one tau loop. Recompute the counterterms
and, where applicable, the share in each of the four theories. -/
def IsMixed (G : Family) (P₀ : Params) (mμ mτ A : ℝ) : Prop :=
  ∃ E M T U : ℝ,
    IsGroupLimit G P₀ ![] E ∧ IsGroupLimit G P₀ ![mμ] M ∧
    IsGroupLimit G P₀ ![mτ] T ∧ IsGroupLimit G P₀ ![mμ, mτ] U ∧
    A = U - M - T + E

end QED.FourLoop.MuonTau

end
