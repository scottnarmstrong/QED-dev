/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.A1SixLR
public import QED.Frozen.WickModel.IsOnePI
public import QED.Frozen.Graded.IsFamilyVertexLimit
public import QED.Frozen.Graded.IsRenormalizedThrough
public import QED.Frozen.Graded.LeptonRep
public import QED.Frozen.Lepton.LeptonFlavors
public import QED.Frozen.OneLoop.IsFormFactorPair
public import QED.TotalProof.Assembly
public import QED.ChainProof.SetDHeadline
public import QED.ChainProof.SetEHeadline

/-!
# Provider for `QED.ThreeLoop.isFormFactorPair_vertexOrderSeven_pauli_limit`

Proves the frozen theorem goal (H₆) (Phase 5 set (e) and total packet, decision D-64) as
`QED.Provider.ThreeLoop.isFormFactorPair_vertexOrderSeven_pauli_limit`, with the binder convention
of decision D-13. The proof combines the headlines of the sets (d) and (e) with the proved limits
of the sets (a), (b) and (c)
(`QED.TotalProof.isFormFactorPair_vertexOrderSeven_pauli_limit_of_sets`).
This module must never import the frozen anchor.
-/

@[expose] public section

open QED.WickModel (Params IsOnePI)
open QED.ThreeLoop (a1SixLR)

namespace QED.Provider.ThreeLoop

/-- (H₆), with implicit data binders and `by assumption` hypotheses (decision D-13). -/
theorem isFormFactorPair_vertexOrderSeven_pauli_limit {P₀ : Params}
    (he : P₀.e ≠ 0 := by assumption) (hm : 0 < P₀.m := by assumption)
    {η : ℝ} (hη : 0 < η := by assumption) :
    ∃ RM : ℝ, ∀ M₁ M₂ c₁ c₂ : ℝ, P₀.m < M₁ → P₀.m < M₂ → RM < M₁ → RM < M₂ →
      1 + c₁ + c₂ = 0 → P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 →
      ∃ δ > 0, ∃ R : ℝ, ∀ mγ Λ : ℝ, 0 < mγ → 0 < Λ → mγ < δ → R < Λ →
        (∃ D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3),
          Graded.IsRenormalizedThrough
            { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
            (Lepton.leptonFlavors
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)) D Graded.leptonRep 2) ∧
        ∀ D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3),
          Graded.IsRenormalizedThrough
            { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
            (Lepton.leptonFlavors
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)) D Graded.leptonRep 2 →
          ∃ q₀ > 0, ∀ p' p : Fin 4 → ℝ, Minkowski.dot p' p' = -P₀.m ^ 2 →
            Minkowski.dot p p = -P₀.m ^ 2 → 0 < p' 0 → 0 < p 0 →
            0 < Minkowski.dot (p' - p) (p' - p) → Minkowski.dot (p' - p) (p' - p) < q₀ →
            (∃ V, Graded.IsFamilyVertexLimit
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Lepton.leptonFlavors
                { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
                (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)) D
              (fun C _ => IsOnePI C) 7 p' p V) ∧
            ∀ V, Graded.IsFamilyVertexLimit
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Lepton.leptonFlavors
                { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
                (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)) D
              (fun C _ => IsOnePI C) 7 p' p V →
              (∃ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F) ∧
              ∀ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F →
                ‖64 * (Real.pi : ℂ) ^ 6 * F.2 / (P₀.e : ℂ) ^ 6 - (a1SixLR : ℂ)‖ < η :=
  QED.TotalProof.isFormFactorPair_vertexOrderSeven_pauli_limit_of_sets
    (fun P₀ he hm η hη =>
      QED.ChainProof.SetDHeadline.isFormFactorPair_vertexSetD_pauli_limit P₀ he hm η hη)
    (fun P₀ he hm η hη =>
      QED.ChainProof.SetEHeadline.isFormFactorPair_vertexSetE_pauli_limit P₀ he hm η hη)
    P₀ he hm η hη

end QED.Provider.ThreeLoop

end
