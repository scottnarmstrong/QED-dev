-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.FourLoop.MuonTau.IsMixed
public import QED.Provider.FourLoop.MuonTau.IaBoth

@[expose] public section

open QED.WickModel (Params)

namespace QED.FourLoop.MuonTau

/-- **Group I(a) with at least one muon loop and at least one tau loop.**
For the measured mass ratios `yμ = m/m_μ` and `yτ = m/m_τ`, the coefficient of `(α/π)⁴` of these
diagrams exists, is unique and is the same number `A` for all charges `e ≠ 0` and all positive
masses with these ratios. It lies between `1.199341e-12` and `1.199660e-12`. -/
theorem Ia_both {yμ yτ : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181)
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    ∃ A ∈ Set.Ioo (1.199341e-12 : ℝ) 1.199660e-12,
      ∀ (P₀ : Params) (mμ mτ : ℝ), P₀.e ≠ 0 → 0 < P₀.m → P₀.m / mμ = yμ → P₀.m / mτ = yτ →
        ∀ B : ℝ, IsMixed .Ia P₀ mμ mτ B ↔ B = A :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact QED.Provider.FourLoop.MuonTau.Ia_both
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end QED.FourLoop.MuonTau

end
-- FROZEN_ANCHOR_SUFFIX_END
