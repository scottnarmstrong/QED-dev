/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.Graded.LeptonRep
public import QED.Frozen.Graded.IsRenormalizedThrough
public import QED.Frozen.Graded.IsLSZResponseMomentThrough
public import QED.Frozen.Lepton.LeptonFlavors
public import QED.Frozen.TwoLoop.A1Four
public import QED.Frozen.Lepton.A2Four
public import QED.GradedProof.Lande.Headline

/-!
# Provider for `QED.Graded.landeFactor_through_two_loops`

Proves the frozen theorem `QED.Graded.landeFactor_through_two_loops` (decision D-88) as
`QED.Provider.Graded.landeFactor_through_two_loops`, with the binder convention of decision D-13,
from `QED.GradedProof.Lande.landeFactor_through_two_loops`.
This module must never import the frozen anchor.
-/

@[expose] public section

open QED.WickModel (Params)
open QED.Graded

namespace QED.Provider.Graded

/-- (G-L₄), with implicit data binders and `by assumption` hypotheses (decision D-13). -/
theorem landeFactor_through_two_loops {n : ℕ} {P₀ : Params} {mH : Fin n → ℝ}
    (he : P₀.e ≠ 0 := by assumption) (hm : 0 < P₀.m := by assumption)
    (hmH : ∀ ℓ, P₀.m < mH ℓ := by assumption) {η : ℝ} (hη : 0 < η := by assumption) :
    ∃ RM : ℝ, ∀ M₁ M₂ c₁ c₂ : ℝ, P₀.m < M₁ → P₀.m < M₂ → RM < M₁ → RM < M₂ →
      1 + c₁ + c₂ = 0 → P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 →
      ∀ MH₁ MH₂ cH₁ cH₂ : Fin n → ℝ, (∀ ℓ, mH ℓ < MH₁ ℓ) → (∀ ℓ, mH ℓ < MH₂ ℓ) →
        (∀ ℓ, RM < MH₁ ℓ) → (∀ ℓ, RM < MH₂ ℓ) → (∀ ℓ, 1 + cH₁ ℓ + cH₂ ℓ = 0) →
        (∀ ℓ, mH ℓ ^ 2 + cH₁ ℓ * MH₁ ℓ ^ 2 + cH₂ ℓ * MH₂ ℓ ^ 2 = 0) →
      ∃ δ > 0, ∃ R : ℝ, ∀ mγ Λ : ℝ, 0 < mγ → 0 < Λ → mγ < δ → R < Λ →
        let P : Params := { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
        let Φ := Lepton.leptonFlavors P fun ℓ => ⟨mH ℓ, MH₁ ℓ, MH₂ ℓ, cH₁ ℓ, cH₂ ℓ⟩
        (∃ D, IsRenormalizedThrough P Φ D leptonRep 2) ∧
        ∀ D, IsRenormalizedThrough P Φ D leptonRep 2 →
          (∃ μ, IsLSZResponseMomentThrough P Φ D 2 μ) ∧
          ∀ μ, IsLSZResponseMomentThrough P Φ D 2 μ →
            |4 * P₀.m * μ / P₀.e - 2 * (1 + P₀.e ^ 2 / (8 * Real.pi ^ 2) +
              P₀.e ^ 4 / (16 * Real.pi ^ 4) *
                (QED.TwoLoop.a1Four + ∑ ℓ, Lepton.a2Four (P₀.m / mH ℓ)))| < η :=
  QED.GradedProof.Lande.landeFactor_through_two_loops P₀ mH he hm hmH η hη

end QED.Provider.Graded

end
