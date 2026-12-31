-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.FourLoop.MuonTau.IsMixed
public import QED.Provider.FourLoop.MuonTau.IIaBoth

@[expose] public section

open QED.WickModel (Params)

namespace QED.FourLoop.MuonTau

/-- **Group II(a) with a muon and a tau.** The bare diagrams of this group have one closed lepton
loop, so none of them contains both leptons. The coefficient, with the counterterm graphs, is
exactly `0`. -/
theorem IIa_both {yμ yτ : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181)
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    ∀ (P₀ : Params) (mμ mτ : ℝ), P₀.e ≠ 0 → 0 < P₀.m → P₀.m / mμ = yμ → P₀.m / mτ = yτ →
      ∀ B : ℝ, IsMixed .IIa P₀ mμ mτ B ↔ B = 0 :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact QED.Provider.FourLoop.MuonTau.IIa_both
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end QED.FourLoop.MuonTau

end
-- FROZEN_ANCHOR_SUFFIX_END
