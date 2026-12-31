-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.FourLoop.MuonTau.IsSingle
public import QED.Provider.FourLoop.MuonTau.IaTau

@[expose] public section

open QED.WickModel (Params)

namespace QED.FourLoop.MuonTau

/-- **Group I(a) with at least one tau loop and no muon loop.**
For the measured mass ratio `yτ = m/m_τ`, the coefficient of `(α/π)⁴` of these diagrams
exists, is unique and is the same number `A` for all charges `e ≠ 0` and all positive masses
with this ratio. It lies between `8.0232e-10` and `8.0254e-10`. -/
theorem Ia_tau {yτ : ℝ}
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    ∃ A ∈ Set.Ioo (8.0232e-10 : ℝ) 8.0254e-10,
      ∀ (P₀ : Params) (mτ : ℝ), P₀.e ≠ 0 → 0 < P₀.m → P₀.m / mτ = yτ →
        ∀ B : ℝ, IsSingle .Ia P₀ mτ B ↔ B = A :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact QED.Provider.FourLoop.MuonTau.Ia_tau
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end QED.FourLoop.MuonTau

end
-- FROZEN_ANCHOR_SUFFIX_END
