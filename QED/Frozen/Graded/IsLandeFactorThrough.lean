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

@[expose] public section

open QED.WickModel (Params)

namespace QED.Graded

/-- (G-L₈) `g` is **the g-factor of the electron through `L` loops, from the LSZ amplitude**, with
heavier leptons of masses `mH` (response definition (G-L₃); quantifiers and order of limits of
(G-L₄), the theorem for `L = 2`). For every `η > 0` there is `R_M` such that for all regulator
fermions of the electron and of every heavier lepton that are heavier than their lepton and than
`R_M` and satisfy the Pauli–Villars conditions, there are `δ > 0` and `R` such that for
`0 < m_γ < δ` and `Λ > R`: counterterms renormalized through order `e^(2L)` exist, and for every
choice of them the magnetic moment `μ` of the LSZ amplitude through `L` loops exists and
`4 m μ / e` (64.16) is within `η` of `g`.

The amplitude is the sum of the orders `e, e³, …, e^(2L+1)` of perturbation theory; no convergence
of the series is asserted. At most one `g` satisfies the condition, and only `e` and `m` of `P₀`
matter. Meant for `e ≠ 0`, `m > 0` and `m < mH ℓ`. -/
def IsLandeFactorThrough {n : ℕ} (P₀ : Params) (mH : Fin n → ℝ) (L : ℕ) (g : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ RM : ℝ, ∀ M₁ M₂ c₁ c₂ : ℝ, P₀.m < M₁ → P₀.m < M₂ → RM < M₁ → RM < M₂ →
      1 + c₁ + c₂ = 0 → P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 →
      ∀ MH₁ MH₂ cH₁ cH₂ : Fin n → ℝ, (∀ ℓ, mH ℓ < MH₁ ℓ) → (∀ ℓ, mH ℓ < MH₂ ℓ) →
        (∀ ℓ, RM < MH₁ ℓ) → (∀ ℓ, RM < MH₂ ℓ) → (∀ ℓ, 1 + cH₁ ℓ + cH₂ ℓ = 0) →
        (∀ ℓ, mH ℓ ^ 2 + cH₁ ℓ * MH₁ ℓ ^ 2 + cH₂ ℓ * MH₂ ℓ ^ 2 = 0) →
      ∃ δ > 0, ∃ R : ℝ, ∀ mγ Λ : ℝ, 0 < mγ → 0 < Λ → mγ < δ → R < Λ →
        let P : Params := { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
        let Φ := Lepton.leptonFlavors P fun ℓ => ⟨mH ℓ, MH₁ ℓ, MH₂ ℓ, cH₁ ℓ, cH₂ ℓ⟩
        (∃ D, IsRenormalizedThrough P Φ D leptonRep L) ∧
        ∀ D, IsRenormalizedThrough P Φ D leptonRep L →
          (∃ μ, IsLSZResponseMomentThrough P Φ D L μ) ∧
          ∀ μ, IsLSZResponseMomentThrough P Φ D L μ → |4 * P₀.m * μ / P₀.e - g| < η

end QED.Graded

end
