/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.Graded.IsLandeFactorThrough
public import QED.Frozen.Lepton.A2Four
public import QED.Frozen.ThreeLoop.A1SixLR
public import QED.Frozen.ThreeLoop.A1SixSetD
public import QED.Frozen.ThreeLoop.A2SixVac
public import QED.Frozen.ThreeLoop.A3Six
public import QED.Frozen.ThreeLoop.IsOrderSevenPauliLimit
public import QED.Frozen.ThreeLoop.IsSetD
public import QED.Frozen.TwoLoop.A1Four
public import QED.Frozen.WickModel.IsOnePI
public import QED.GradedProof.LeptonFamilies.MuonTau

/-!
# Provider for `QED.Graded.exists_landeFactor_lepton`

Proves the frozen theorem `QED.Graded.exists_landeFactor_lepton` as
`QED.Provider.Graded.exists_landeFactor_lepton`, with the binder convention of decision
D-13, from `QED.LeptonFamilies.exists_landeFactor_lepton`.
This module must never import the frozen anchor.
-/

@[expose] public section

open QED.WickModel (Params IsOnePI)
open QED.Graded

namespace QED.Provider.Graded

/-- (G-L₁₀). -/
theorem exists_landeFactor_lepton :
    ∃ L : ℝ → ℝ, ∀ (n : ℕ) (P₀ : Params) (mH : Fin n → ℝ), P₀.e ≠ 0 → 0 < P₀.m →
      (∀ ℓ, P₀.m < mH ℓ) →
      ThreeLoop.IsOrderSevenPauliLimit P₀ mH (fun C _ => IsOnePI C ∧ ThreeLoop.IsSetD C)
          (ThreeLoop.a1SixSetD + ∑ ℓ, L (P₀.m / mH ℓ)) ∧
        IsLandeFactorThrough P₀ mH 3 (2 * (1 + P₀.e ^ 2 / (8 * Real.pi ^ 2) +
          P₀.e ^ 4 / (16 * Real.pi ^ 4) * (TwoLoop.a1Four + ∑ ℓ, Lepton.a2Four (P₀.m / mH ℓ)) +
          P₀.e ^ 6 / (64 * Real.pi ^ 6) * (ThreeLoop.a1SixLR +
            ∑ ℓ, (ThreeLoop.a2SixVac (P₀.m / mH ℓ) + L (P₀.m / mH ℓ)) +
            ∑ ℓ, ∑ ℓ' ∈ Finset.Ioi ℓ, ThreeLoop.a3Six (P₀.m / mH ℓ) (P₀.m / mH ℓ')))) :=
  LeptonFamilies.exists_landeFactor_lepton

end QED.Provider.Graded

end
