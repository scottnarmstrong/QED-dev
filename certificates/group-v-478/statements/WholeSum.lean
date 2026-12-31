/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.FourLoop.IsOrderNineCoefficient
public import QED.Frozen.TwoLoop.A1Four
public import QED.Frozen.ThreeLoop.A1SixLR

open Matrix Complex Filter Topology
open QED.WickModel (Params IsOnePI)
open QED.Graded QED.FourLoop QED.OneLoop

namespace QED.Certificate478

/-- The approved proposition, independently of its archived proof. -/
@[expose] public def WholeSum : Prop :=
    ∃ A : ℝ, IsOrderNineCoefficient A ∧ (∀ B, IsOrderNineCoefficient B → B = A) ∧
      |A - (-1.9122457649264455741526471674398300088200)| ≤ 987060001 / 10 ^ 40 ∧
      ∀ P₀ : Params, P₀.e ≠ 0 → 0 < P₀.m → ∀ η : ℝ, 0 < η →
        ∃ RM : ℝ, ∀ M₁ M₂ c₁ c₂ : ℝ, P₀.m < M₁ → P₀.m < M₂ → RM < M₁ → RM < M₂ →
          1 + c₁ + c₂ = 0 → P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 →
          ∃ δ > 0, ∃ R : ℝ, ∀ mγ Λ : ℝ, 0 < mγ → 0 < Λ → mγ < δ → R < Λ →
            let P : Params := { P₀ with
              M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
            let Φ := electronFlavors P
            (∃ D, IsRenormalizedThrough P Φ D leptonRep 3) ∧
            ∀ D, IsRenormalizedThrough P Φ D leptonRep 3 →
              ∃ q₀ > 0, ∀ p' p : Fin 4 → ℝ, Minkowski.dot p' p' = -P₀.m ^ 2 →
                Minkowski.dot p p = -P₀.m ^ 2 → 0 < p' 0 → 0 < p 0 →
                0 < Minkowski.dot (p' - p) (p' - p) → Minkowski.dot (p' - p) (p' - p) < q₀ →
                let Lim (V : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :=
                  ∀ ν i j, Tendsto (fun ε => ∑ n ∈ Finset.range 5,
                    familyVertex { P with ε := ε } Φ D (fun C _ => IsOnePI C)
                      (2 * n + 1) p' p ν i j)
                    (𝓝[>] 0) (𝓝 (V ν i j))
                (∃ V, Lim V) ∧ ∀ V, Lim V →
                  (∃ F : ℂ × ℂ, IsFormFactorPair P₀.e P₀.m p' p V F) ∧
                  ∀ F : ℂ × ℂ, IsFormFactorPair P₀.e P₀.m p' p V F →
                    ‖F.2 - ((P₀.e ^ 2 / (8 * Real.pi ^ 2) +
                      P₀.e ^ 4 / (16 * Real.pi ^ 4) * QED.TwoLoop.a1Four +
                      P₀.e ^ 6 / (64 * Real.pi ^ 6) * QED.ThreeLoop.a1SixLR +
                      P₀.e ^ 8 / (256 * Real.pi ^ 8) * A : ℝ) : ℂ)‖ < η

end QED.Certificate478
