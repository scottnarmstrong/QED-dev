-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.IsOrderSevenPauliLimit
public import QED.Frozen.WickModel.IsOnePI
public import QED.Provider.ThreeLoop.ExistsOrderSevenPauliLimitMuonTau

@[expose] public section

open QED.WickModel (Params IsOnePI)

namespace QED.ThreeLoop

/-- (HMμτ) **The coefficient with the muon and the tau.** For mass ratios in the intervals of AKN
Table 1 the coefficient exists and lies between `1.181233` and `1.181235` (Passera (22): `1.181 234
016 827(19)`; without the muon and the tau `1.181 241 456…`). The interval is narrow enough to see
the muon terms (`-7.4 × 10⁻⁶`) but not the tau terms (`-6.6 × 10⁻⁸`) or (Mu₅) (`1.9 × 10⁻¹³`). It
does not follow from (HM₆) alone, which gives no size of `L`. -/
theorem exists_isOrderSevenPauliLimit_muon_tau (P₀ : Params) (mμ mτ : ℝ) (he : P₀.e ≠ 0)
    (hm : 0 < P₀.m) (hμ : P₀.m / mμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181)
    (hτ : P₀.m / mτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    ∃ A ∈ Set.Ioo (1.181233 : ℝ) 1.181235, IsOrderSevenPauliLimit P₀ ![mμ, mτ]
      (fun C _ => IsOnePI C) A :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact QED.Provider.ThreeLoop.exists_isOrderSevenPauliLimit_muon_tau
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end QED.ThreeLoop

end
-- FROZEN_ANCHOR_SUFFIX_END
