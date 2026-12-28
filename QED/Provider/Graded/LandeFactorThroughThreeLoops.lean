/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.Graded.IsLSZResponseMomentThrough
public import QED.Frozen.Graded.IsRenormalizedThrough
public import QED.Frozen.Graded.LeptonRep
public import QED.Frozen.Lepton.LeptonFlavors
public import QED.Frozen.ThreeLoop.A1SixLR
public import QED.Frozen.TwoLoop.A1Four
public import QED.GradedProof.Lande.HeadlineThree

/-!
# Provider for `QED.Graded.landeFactor_through_three_loops`

Proves the frozen theorem `QED.Graded.landeFactor_through_three_loops` as
`QED.Provider.Graded.landeFactor_through_three_loops`, with the binder convention of decision D-13,
from `QED.GradedProof.Lande.landeFactor_through_three_loops`.
This module must never import the frozen anchor.
-/

@[expose] public section

open QED.WickModel (Params)
open QED.Graded

namespace QED.Provider.Graded

/-- (G-L₇), with implicit data binders and `by assumption` hypotheses (decision D-13). -/
theorem landeFactor_through_three_loops {P₀ : Params}
    (he : P₀.e ≠ 0 := by assumption) (hm : 0 < P₀.m := by assumption) {η : ℝ}
    (hη : 0 < η := by assumption) :
    ∃ RM : ℝ, ∀ M₁ M₂ c₁ c₂ : ℝ, P₀.m < M₁ → P₀.m < M₂ → RM < M₁ → RM < M₂ →
      1 + c₁ + c₂ = 0 → P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 →
      ∃ δ > 0, ∃ R : ℝ, ∀ mγ Λ : ℝ, 0 < mγ → 0 < Λ → mγ < δ → R < Λ →
        let P : Params := { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
        let Φ := Lepton.leptonFlavors P (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)
        (∃ D, IsRenormalizedThrough P Φ D leptonRep 3) ∧
        ∀ D, IsRenormalizedThrough P Φ D leptonRep 3 →
          (∃ μ, IsLSZResponseMomentThrough P Φ D 3 μ) ∧
          ∀ μ, IsLSZResponseMomentThrough P Φ D 3 μ →
            |4 * P₀.m * μ / P₀.e - 2 * (1 + P₀.e ^ 2 / (8 * Real.pi ^ 2) +
              P₀.e ^ 4 / (16 * Real.pi ^ 4) * QED.TwoLoop.a1Four +
              P₀.e ^ 6 / (64 * Real.pi ^ 6) * QED.ThreeLoop.a1SixLR)| < η :=
  GradedProof.Lande.landeFactor_through_three_loops P₀ he hm η hη

end QED.Provider.Graded

end
