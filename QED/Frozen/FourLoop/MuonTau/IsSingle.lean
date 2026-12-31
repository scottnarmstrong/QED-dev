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

/-- At least one loop of h, with electrons allowed and no other heavy species.
Both on-shell limits are required, including the one with no heavy leptons. -/
def IsSingle (G : Family) (P₀ : Params) (mh A : ℝ) : Prop :=
  ∃ E H : ℝ, IsGroupLimit G P₀ ![] E ∧ IsGroupLimit G P₀ ![mh] H ∧ A = H - E

end QED.FourLoop.MuonTau

end
