-- FROZEN_ANCHOR_PREFIX_BEGIN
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
public import QED.Provider.Graded.LandeFactorThroughTwoLoops

@[expose] public section

open QED.WickModel (Params)

namespace QED.Graded

/-- (G-L₄) **The electron's magnetic moment through two loops, from the LSZ amplitude** (response
definition (G-L₃); decisions D-9, D-44.1, D-88). The binders, quantifier order and conditions of
(X₂). For every `η > 0` there is `R_M` such that for all regulator fermions of the electron and of
every heavy lepton that are heavier than their lepton and than `R_M` and satisfy the Pauli–Villars
conditions, there are `δ > 0` and `R` such that for `0 < m_γ < δ` and `Λ > R`: counterterms
renormalized through order `e⁴` exist, and for every choice of them the magnetic moment `μ` through
two loops exists and `g = 4 m μ / e` (64.16) is within `η` of
`2 (1 + e²/(8π²) + e⁴/(16π⁴) (A₁⁽⁴⁾ + ∑_ℓ A₂⁽⁴⁾(m/m_ℓ)))`, that is, of
`2 (1 + α/(2π) + (α/π)² (A₁⁽⁴⁾ + ∑_ℓ A₂⁽⁴⁾(m/m_ℓ)))` with `α = e²/(4π)`.

The amplitude is the sum of the orders `e`, `e³`, `e⁵` of the perturbation series, each the
iterated limit (G-L₁) at fixed regulators; no convergence of the series is asserted. -/
theorem landeFactor_through_two_loops {n : ℕ} (P₀ : Params) (mH : Fin n → ℝ) (he : P₀.e ≠ 0)
    (hm : 0 < P₀.m) (hmH : ∀ ℓ, P₀.m < mH ℓ) (η : ℝ) (hη : 0 < η) :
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
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact QED.Provider.Graded.landeFactor_through_two_loops
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end QED.Graded

end
-- FROZEN_ANCHOR_SUFFIX_END
