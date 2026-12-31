/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.Graded.IsFamilyVertexLimit
public import QED.Frozen.Graded.IsRenormalizedThrough
public import QED.Frozen.Graded.LeptonRep
public import QED.Frozen.Graded.CountertermsWithLevel
public import QED.Frozen.Lepton.LeptonFlavors
public import QED.Frozen.OneLoop.IsFormFactorPair
public import QED.Frozen.FourLoop.IsTwoLoopVPShareOnShell
public import QED.Frozen.FourLoop.IsVPChainTwoShareOnShell
public import QED.Frozen.FourLoop.MuonTau.FamilySelect

@[expose] public section

open QED.WickModel (Params)

namespace QED.FourLoop.MuonTau

/-- At fixed charge and masses, A is the coefficient of (α/π)^4 for the whole
group in the theory with heavy mass vector mH. Each occurrence includes the
electron. The two group-II shares use the same flavours as the vertex. -/
def IsGroupLimit (G : Family) {n : ℕ} (P₀ : Params) (mH : Fin n → ℝ) (A : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ RM : ℝ, ∀ M₁ M₂ c₁ c₂ : ℝ, P₀.m < M₁ → P₀.m < M₂ → RM < M₁ → RM < M₂ →
      1 + c₁ + c₂ = 0 → P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 →
      ∀ MH₁ MH₂ cH₁ cH₂ : Fin n → ℝ, (∀ ℓ, mH ℓ < MH₁ ℓ) → (∀ ℓ, mH ℓ < MH₂ ℓ) →
        (∀ ℓ, RM < MH₁ ℓ) → (∀ ℓ, RM < MH₂ ℓ) → (∀ ℓ, 1 + cH₁ ℓ + cH₂ ℓ = 0) →
        (∀ ℓ, mH ℓ ^ 2 + cH₁ ℓ * MH₁ ℓ ^ 2 + cH₂ ℓ * MH₂ ℓ ^ 2 = 0) →
      ∃ δ > 0, ∃ R : ℝ, ∀ mγ Λ : ℝ, 0 < mγ → 0 < Λ → mγ < δ → R < Λ →
        ∀ P : Params, P = { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ } →
        let Φ := Lepton.leptonFlavors P fun ℓ => ⟨mH ℓ, MH₁ ℓ, MH₂ ℓ, cH₁ ℓ, cH₂ ℓ⟩
        (∃ D, Graded.IsRenormalizedThrough P Φ D Graded.leptonRep 2) ∧
        ∀ D, Graded.IsRenormalizedThrough P Φ D Graded.leptonRep 2 →
          let test (D' : Graded.Counterterms (Fin 3 ⊕ Fin n × Fin 3)) : Prop :=
            ∃ q₀ > 0, ∀ p' p : Fin 4 → ℝ, Minkowski.dot p' p' = -P₀.m ^ 2 →
              Minkowski.dot p p = -P₀.m ^ 2 → 0 < p' 0 → 0 < p 0 →
              0 < Minkowski.dot (p' - p) (p' - p) → Minkowski.dot (p' - p) (p' - p) < q₀ →
              (∃ V, Graded.IsFamilyVertexLimit P Φ D' G.select 9 p' p V) ∧
              ∀ V, Graded.IsFamilyVertexLimit P Φ D' G.select 9 p' p V →
                (∃ F : ℂ × ℂ, OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F) ∧
                ∀ F : ℂ × ℂ, OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F →
                  ‖256 * (Real.pi : ℂ) ^ 8 * F.2 / (P₀.e : ℂ) ^ 8 - (A : ℂ)‖ < η
          let withShare (S : ℝ × ℝ × ℝ → Prop) : Prop :=
            (∃ s, S s) ∧ ∀ s, S s → test (D.withLevel 2 (fun _ => s) (D.d₃ 2))
          match G with
          | .Ia | .Ib => test D
          | .IIa => withShare (Shares.IsTwoLoopVPShareOnShell P Φ D)
          | .IIc => withShare (Shares.IsVPChainTwoShareOnShell P Φ D)

end QED.FourLoop.MuonTau

end
