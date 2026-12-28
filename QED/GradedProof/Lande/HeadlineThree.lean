/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.Lande.LszVertex
public import QED.GradedProof.Lande.ThreeLoopVertex

/-!
# The electron's `g` through three loops, from the LSZ amplitude

`landeFactor_through_three_loops`: the three-loop successor of
`QED.Graded.landeFactor_through_two_loops`, for the electron without heavy leptons.
-/

@[expose] public section

open QED.WickModel (Params)
open QED.Graded

namespace QED.GradedProof.Lande

/-- **The electron's magnetic moment through three loops, from the LSZ amplitude** (response
definition). The binders and the order of limits of (H₆). For every `η > 0` there is `R_M` such that
for all regulator fermions heavier than the electron and than `R_M` that satisfy the Pauli–Villars
conditions, there are `δ > 0` and `R` such that for `0 < m_γ < δ` and `Λ > R`: counterterms
renormalized through order `e⁶` exist, and for every choice of them the magnetic moment `μ` of the
LSZ amplitude through three loops exists and `g = 4 m μ / e` is within `η` of
`2 (1 + e²/(8π²) + e⁴/(16π⁴) A₁⁽⁴⁾ + e⁶/(64π⁶) A₁⁽⁶⁾)`, that is, of
`2 (1 + α/(2π) + (α/π)² A₁⁽⁴⁾ + (α/π)³ A₁⁽⁶⁾)`. No heavy leptons. -/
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
              P₀.e ^ 6 / (64 * Real.pi ^ 6) * QED.ThreeLoop.a1SixLR)| < η := by
  obtain ⟨RM, h⟩ := landeFactor_vertex_through_three_loops P₀ he hm η hη
  refine ⟨RM, fun M₁ M₂ c₁ c₂ hM₁ hM₂ hRM₁ hRM₂ hc₁ hc₂ => ?_⟩
  obtain ⟨δ, hδ, R, h⟩ := h M₁ M₂ c₁ c₂ hM₁ hM₂ hRM₁ hRM₂ hc₁ hc₂
  refine ⟨δ, hδ, R, fun mγ Λ hmγ hΛ hmγδ hΛR => ?_⟩
  obtain ⟨hex, h⟩ := h mγ Λ hmγ hΛ hmγδ hΛR
  refine ⟨hex, fun D hD => ?_⟩
  have hiff (μ : ℝ) := isLSZResponseMomentThrough_iff_vertex (μ := μ)
    (P := { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ })
    ⟨he, hm, hmγ, hΛ, hM₁, hM₂, hc₁, hc₂⟩ hD (by norm_num) (by norm_num) le_rfl
  obtain ⟨⟨μ, hμ⟩, hall⟩ := h D hD
  exact ⟨⟨μ, (hiff μ).2 hμ⟩, fun μ' hμ' => hall μ' ((hiff μ').1 hμ')⟩

end QED.GradedProof.Lande

end
