-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.FourLoop.MuonTau.IsSingle
public import QED.Provider.FourLoop.MuonTau.IaMuon

@[expose] public section

open QED.WickModel (Params)

namespace QED.FourLoop.MuonTau

/-- **Group I(a) with at least one muon loop and no tau loop.**
For the measured mass ratio `yμ = m/m_μ`, the coefficient of `(α/π)⁴` of these diagrams
exists, is unique and is the same number `A` for all charges `e ≠ 0` and all positive masses
with this ratio. It lies between `2.264474347e-7` and `2.264474556e-7`. -/
theorem Ia_muon {yμ : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181) :
    ∃ A ∈ Set.Ioo (2.264474347e-7 : ℝ) 2.264474556e-7,
      ∀ (P₀ : Params) (mμ : ℝ), P₀.e ≠ 0 → 0 < P₀.m → P₀.m / mμ = yμ →
        ∀ B : ℝ, IsSingle .Ia P₀ mμ B ↔ B = A :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact QED.Provider.FourLoop.MuonTau.Ia_muon
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end QED.FourLoop.MuonTau

end
-- FROZEN_ANCHOR_SUFFIX_END
