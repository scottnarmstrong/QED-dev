/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.WickModel.IsOnePI
public import QED.Frozen.Graded.IsFamilyVertexLimit
public import QED.Frozen.Graded.IsRenormalizedThrough
public import QED.Frozen.Graded.LeptonRep
public import QED.Frozen.Graded.CountertermsWithLevel
public import QED.Frozen.OneLoop.IsFormFactorPair
public import QED.Frozen.FourLoop.ElectronFlavors

@[expose] public section

open QED.WickModel (Params Contraction IsOnePI)

namespace QED.FourLoop

/-- **The graphs `Sel` contribute `A` to the coefficient of `(α/π)⁴`, where the level-`2` electron
counterterms are the share `Share`.** The binders and conditions are those of `IsOrderNineLimit`,
with one more clause, as in the three-loop theorem for set (c): for all counterterms `D`
renormalized on shell through order `e⁴`,
* there is a triple `s = (d₁, d₂, d_m)` with `Share P D s`; and
* for every such triple the statement holds for the graphs `Sel` evaluated at `D` with the level-`2`
  electron counterterms (of every flavour) replaced by `s`; the photon counterterm `d₃` of level `2`
  is kept.

The replacement is needed because the full level-`2` counterterms also renormalize the three-loop
subgraphs of the other groups. Nothing is assumed about the level-`2` values of `D`, and the
existence of counterterms through order `e⁶` is not claimed. The result is the contribution of a
group of diagrams only if `Sel` is such a group and `Share` its own share. -/
def IsOrderNineShareLimit
    (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Graded.Grading κ → Prop)
    (Share : Params → Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3) → ℝ × ℝ × ℝ → Prop)
    (A : ℝ) : Prop :=
  ∀ P₀ : Params, P₀.e ≠ 0 → 0 < P₀.m → ∀ η : ℝ, 0 < η →
    ∃ RM : ℝ, ∀ M₁ M₂ c₁ c₂ : ℝ, P₀.m < M₁ → P₀.m < M₂ → RM < M₁ → RM < M₂ →
      1 + c₁ + c₂ = 0 → P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 →
      ∃ δ > 0, ∃ R : ℝ, ∀ mγ Λ : ℝ, 0 < mγ → 0 < Λ → mγ < δ → R < Λ →
        ∀ P : Params, P = { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ } →
        (∃ D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3),
          Graded.IsRenormalizedThrough P (electronFlavors P) D Graded.leptonRep 2) ∧
        ∀ D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3),
          Graded.IsRenormalizedThrough P (electronFlavors P) D Graded.leptonRep 2 →
          (∃ s : ℝ × ℝ × ℝ, Share P D s) ∧
          ∀ s : ℝ × ℝ × ℝ, Share P D s →
          ∃ q₀ > 0, ∀ p' p : Fin 4 → ℝ, Minkowski.dot p' p' = -P₀.m ^ 2 →
            Minkowski.dot p p = -P₀.m ^ 2 → 0 < p' 0 → 0 < p 0 →
            0 < Minkowski.dot (p' - p) (p' - p) → Minkowski.dot (p' - p) (p' - p) < q₀ →
            (∃ V, Graded.IsFamilyVertexLimit P (electronFlavors P)
              (D.withLevel 2 (fun _ => s) (D.d₃ 2)) (fun C g => IsOnePI C ∧ Sel C g) 9 p' p V) ∧
            ∀ V, Graded.IsFamilyVertexLimit P (electronFlavors P)
              (D.withLevel 2 (fun _ => s) (D.d₃ 2)) (fun C g => IsOnePI C ∧ Sel C g) 9 p' p V →
              (∃ F : ℂ × ℂ, OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F) ∧
              ∀ F : ℂ × ℂ, OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F →
                ‖256 * (Real.pi : ℂ) ^ 8 * F.2 / (P₀.e : ℂ) ^ 8 - (A : ℂ)‖ < η

end QED.FourLoop

end
