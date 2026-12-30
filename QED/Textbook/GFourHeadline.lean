/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.GFour

/-! # The four-loop Landé factor and the Pauli coefficient enclosures -/

@[expose] public section

open Matrix Complex Filter Topology
open QED.WickModel (Params IsOnePI)
open QED.Graded QED.FourLoop QED.OneLoop
open QED.OrderNine (Regulated)

namespace QED.GradedProof.Lande

/-- **The electron's Landé factor through four loops, from the LSZ magnetic response.**
Assume existence and uniqueness through order eight of the on-shell counterterms, and the
complete four-loop Pauli coefficient theorem. The order-nine coefficient exists, is unique,
and satisfies the displayed enclosure. The two- and three-loop coefficients satisfy their
displayed enclosures. For every nonzero electron charge and positive electron mass, the
electron-only Landé factor is twice the sum of the tree term and the four perturbative
corrections in the sense of the nested regulator limits: on-shell counterterms through order
eight exist, and for every choice the magnetic moment exists and every such moment gives
the stated Landé factor in the limit. The response uses LSZ amplitudes through order nine. -/
theorem landeFactor_through_four_loops
    (H4 : ∀ P : Params, Regulated P →
      (∃ D, IsRenormalizedThrough P (electronFlavors P) D leptonRep 4) ∧
      ∀ D E, IsRenormalizedThrough P (electronFlavors P) D leptonRep 4 →
        IsRenormalizedThrough P (electronFlavors P) E leptonRep 4 →
        QED.Numerical.Level.Agree D E 4)
    (hPauli :
    ∃ A : ℝ, IsOrderNineCoefficient A ∧ (∀ B, IsOrderNineCoefficient B → B = A) ∧
      |A - (-1.9122457649264455741526471674398300088200)| ≤ 987060001 / 10 ^ 40 ∧
      ∀ P₀ : Params, P₀.e ≠ 0 → 0 < P₀.m → ∀ η : ℝ, 0 < η →
        ∃ RM : ℝ, ∀ M₁ M₂ c₁ c₂ : ℝ, P₀.m < M₁ → P₀.m < M₂ →
          RM < M₁ → RM < M₂ →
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
                      P₀.e ^ 8 / (256 * Real.pi ^ 8) * A : ℝ) : ℂ)‖ < η) :
    ∃ A : ℝ, IsOrderNineCoefficient A ∧ (∀ B, IsOrderNineCoefficient B → B = A) ∧
      |A - (-1.9122457649264455741526471674398300088200)| ≤ 987060001 / 10 ^ 40 ∧
      (-0.32847896557919380 < QED.TwoLoop.a1Four ∧
        QED.TwoLoop.a1Four < -0.32847896557919376) ∧
      (1.1812414565871995 < QED.ThreeLoop.a1SixLR ∧
        QED.ThreeLoop.a1SixLR < 1.1812414565872003) ∧
      ∀ P₀ : Params, P₀.e ≠ 0 → 0 < P₀.m →
        IsLandeFactorThrough P₀ (Fin.elim0 : Fin 0 → ℝ) 4
          (2 * (1 + P₀.e ^ 2 / (8 * Real.pi ^ 2) +
            P₀.e ^ 4 / (16 * Real.pi ^ 4) * QED.TwoLoop.a1Four +
            P₀.e ^ 6 / (64 * Real.pi ^ 6) * QED.ThreeLoop.a1SixLR +
            P₀.e ^ 8 / (256 * Real.pi ^ 8) * A)) := by
  obtain ⟨A, hA, hu, hb, -⟩ := hPauli
  exact ⟨A, hA, hu, hb, QED.TwoLoop.a1Four_bounds_fine, QED.ThreeLoop.a1SixLR_bounds,
    landeFactor_through_four_loops_of hA (fun P hp => (H4 P hp).1)⟩

end QED.GradedProof.Lande

end
