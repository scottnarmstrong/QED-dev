-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.Graded.IsLandeFactorThrough
public import QED.Frozen.Lepton.A2Four
public import QED.Frozen.ThreeLoop.IsOrderSevenPauliLimit
public import QED.Frozen.TwoLoop.A1Four
public import QED.Frozen.WickModel.IsOnePI
public import QED.Provider.Graded.ExistsLandeFactorMuonTau

@[expose] public section

open QED.WickModel (Params IsOnePI)

namespace QED.Graded

/-- (G-L₉) **The electron's g-factor through three loops with the muon and the tau**, from the LSZ
amplitude (G-L₈). For mass ratios `yμ = m/m_μ` and `yτ = m/m_τ` in the intervals of AKN Table 1, as
in (HMμτ), there is one number `A` between `1.181233` and `1.181235`, the same for every charge
`e ≠ 0` and all positive masses with these ratios, such that
* `A` is the sixth-order coefficient of the 1PI vertex (Mu₆), as in (HMμτ);
* `g` through three loops is
  `2 (1 + α/(2π) + (α/π)² (A₁⁽⁴⁾ + A₂⁽⁴⁾(yμ) + A₂⁽⁴⁾(yτ)) + (α/π)³ A)` with `α = e²/(4π)`.
Compare Passera (22), at slightly different mass ratios: `1.181 234 016 827(19)`. -/
theorem exists_landeFactor_muon_tau {yμ yτ : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181)
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    ∃ A ∈ Set.Ioo (1.181233 : ℝ) 1.181235, ∀ (P₀ : Params) (mμ mτ : ℝ), P₀.e ≠ 0 → 0 < P₀.m →
      P₀.m / mμ = yμ → P₀.m / mτ = yτ →
      ThreeLoop.IsOrderSevenPauliLimit P₀ ![mμ, mτ] (fun C _ => IsOnePI C) A ∧
        IsLandeFactorThrough P₀ ![mμ, mτ] 3
          (2 * (1 + P₀.e ^ 2 / (8 * Real.pi ^ 2) + P₀.e ^ 4 / (16 * Real.pi ^ 4) *
            (TwoLoop.a1Four + Lepton.a2Four yμ + Lepton.a2Four yτ) +
            P₀.e ^ 6 / (64 * Real.pi ^ 6) * A)) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact QED.Provider.Graded.exists_landeFactor_muon_tau
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end QED.Graded

end
-- FROZEN_ANCHOR_SUFFIX_END
