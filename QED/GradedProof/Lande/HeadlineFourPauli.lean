/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.Lande.FourLoopPauliSum
public import QED.FourLoop.GroupV.WholeSum

/-!
# Electron-only 1PI Pauli sum through four loops, assuming the group V enclosure
-/

public section

open Matrix Complex Filter Topology
open QED.WickModel (Params IsOnePI)
open QED.Graded QED.OneLoop QED.FourLoop QED.FourLoop.GroupV

namespace QED.GradedProof.Lande

/-- Assuming the group V enclosure, in QED with electrons and photons and no muon or tau loops,
the order-nine Pauli coefficient `A` exists, is unique and lies in the stated interval. For every
nonzero charge and positive electron mass, on-shell counterterms through `e⁶` exist in the
specified regulator range. For every such choice, sum the 1PI vertex orders `e`, `e³`, `e⁵`, `e⁷`
and `e⁹` with that same choice. Take `ε` to zero from above, then approach zero spacelike
transfer on shell, remove the photon mass and cutoff jointly, and finally send both regulator
fermion masses to infinity, in the nested tolerance sense below. The resulting Pauli value
`aₑ = F₂(0)` is `x/2 + x² a1Four + x³ a1SixLR + x⁴ A`, where `x = α/π` and `α = e²/(4π)`.
The corresponding Landé statement and LSZ comparison require renormalization through `e⁸`.
No convergence of the perturbation series is claimed. -/
theorem electron_pauli_through_four_loops_of_groupV
    (hV : ∀ a, IsGroupVCoefficient a →
      |a - (-2.176866027739540077443259355895893938670255434563835178860934744602)| ≤
      1 / 10 ^ 50) :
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
                      P₀.e ^ 8 / (256 * Real.pi ^ 8) * A : ℝ) : ℂ)‖ < η := by
  obtain ⟨⟨A, hA, hu⟩, hb⟩ := existsUnique_orderNine_of_groupV hV
  exact ⟨A, hA, hu, hb A hA, electron_pauli_through_four_loops_of hA⟩

end QED.GradedProof.Lande

end
