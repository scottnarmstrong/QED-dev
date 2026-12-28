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
public import QED.GradedProof.LeptonFamilies.MuonTau

/-!
# Provider for `QED.Graded.exists_landeFactor_muon_tau`

Proves the frozen theorem `QED.Graded.exists_landeFactor_muon_tau` as
`QED.Provider.Graded.exists_landeFactor_muon_tau`, with the binder convention of decision
D-13, from `QED.LeptonFamilies.exists_landeFactor_muon_tau`.
This module must never import the frozen anchor.
-/

@[expose] public section

open QED.WickModel (Params IsOnePI)
open QED.Graded

namespace QED.Provider.Graded

/-- (G-L₉), with implicit data binders and `by assumption` hypotheses (decision D-13). -/
theorem exists_landeFactor_muon_tau {yμ yτ : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181 := by assumption)
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604 := by assumption) :
    ∃ A ∈ Set.Ioo (1.181233 : ℝ) 1.181235, ∀ (P₀ : Params) (mμ mτ : ℝ), P₀.e ≠ 0 → 0 < P₀.m →
      P₀.m / mμ = yμ → P₀.m / mτ = yτ →
      ThreeLoop.IsOrderSevenPauliLimit P₀ ![mμ, mτ] (fun C _ => IsOnePI C) A ∧
        IsLandeFactorThrough P₀ ![mμ, mτ] 3
          (2 * (1 + P₀.e ^ 2 / (8 * Real.pi ^ 2) + P₀.e ^ 4 / (16 * Real.pi ^ 4) *
            (TwoLoop.a1Four + Lepton.a2Four yμ + Lepton.a2Four yτ) +
            P₀.e ^ 6 / (64 * Real.pi ^ 6) * A)) :=
  LeptonFamilies.exists_landeFactor_muon_tau hμ hτ

end QED.Provider.Graded

end
