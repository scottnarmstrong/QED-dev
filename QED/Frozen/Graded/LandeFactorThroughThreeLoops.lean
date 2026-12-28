-- FROZEN_ANCHOR_PREFIX_BEGIN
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
public import QED.Provider.Graded.LandeFactorThroughThreeLoops

@[expose] public section

open QED.WickModel (Params)

namespace QED.Graded

/-- (G-L₇) **The electron's magnetic moment through three loops, from the LSZ amplitude** (response
definition (G-L₃); decisions D-9, D-37, D-44.1). The binders, quantifier order and conditions of
(H₆), with renormalization through order `e⁶`. Let `e ≠ 0` and `m > 0`. For every `η > 0` there is
`R_M` such that for all regulator fermions heavier than the electron and than `R_M` that satisfy the
Pauli–Villars conditions, there are `δ > 0` and `R` such that for `0 < m_γ < δ` and `Λ > R`:
counterterms renormalized through order `e⁶` exist, and for every choice of them the magnetic moment
`μ` through three loops exists and `g = 4 m μ / e` (64.16) is within `η` of
`2 (1 + e²/(8π²) + e⁴/(16π⁴) A₁⁽⁴⁾ + e⁶/(64π⁶) A₁⁽⁶⁾)`, that is, of
`2 (1 + α/(2π) + (α/π)² A₁⁽⁴⁾ + (α/π)³ A₁⁽⁶⁾)` with `α = e²/(4π)`.

The amplitude is the sum of the orders `e`, `e³`, `e⁵`, `e⁷` of the perturbation series, each the
iterated limit (G-L₁) at fixed regulators; no convergence of the series is asserted. Flavours as in
(H₆): the electron and its regulators, no heavy lepton. -/
theorem landeFactor_through_three_loops (P₀ : Params) (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    (η : ℝ) (hη : 0 < η) :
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
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact QED.Provider.Graded.landeFactor_through_three_loops
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end QED.Graded

end
-- FROZEN_ANCHOR_SUFFIX_END
