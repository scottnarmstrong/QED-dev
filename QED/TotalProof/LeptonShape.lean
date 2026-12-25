/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.Graded.CountertermsWithLevel
public import QED.Frozen.ThreeLoop.IsOrderSevenPauliLimit
public import QED.Frozen.ThreeLoop.IsVPShareOnShell
public import QED.Frozen.ThreeLoop.KappaFour
public import QED.Frozen.ThreeLoop.PiHatFour
public import QED.Frozen.ThreeLoop.PiHatTwo

/-!
# Statement shapes for three-loop Pauli limits with heavy leptons

The counterpart of `QED/TotalProof/ShapeStmt.lean` for `n` heavy leptons (decision D-72). The sets
(a), (b) and (d) use the frozen predicate `QED.ThreeLoop.IsOrderSevenPauliLimit`. The sets (c) and
(e) need the vacuum-polarization share of the level-one counterterms; their predicate is defined
here. The heavy-lepton terms of the sets (a), (b) and (c) are integrals over the photon variable,
with the mass ratio `y = m/m_ℓ`.
-/

@[expose] public section

open QED.WickModel (Params Contraction)

namespace QED.TotalProof

/-- Graded counterterm data for the electron block and `n` heavy leptons. -/
abbrev LeptonCt (n : ℕ) : Type := Graded.Counterterms (Fin 3 ⊕ Fin n × Fin 3)

/-- The predicate `QED.ThreeLoop.IsOrderSevenPauliLimit` with the vacuum-polarization share `s` of
the level-one counterterms and the counterterm data `dat D s`, as in the frozen (HS₆) and (HE₆). -/
def IsOrderSevenPauliShareLimit {n : ℕ} (P₀ : Params) (mH : Fin n → ℝ)
    (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Graded.Grading κ → Prop)
    (dat : LeptonCt n → ℝ × ℝ × ℝ → LeptonCt n) (A : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ RM : ℝ, ∀ M₁ M₂ c₁ c₂ : ℝ, P₀.m < M₁ → P₀.m < M₂ → RM < M₁ → RM < M₂ →
      1 + c₁ + c₂ = 0 → P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 →
      ∀ MH₁ MH₂ cH₁ cH₂ : Fin n → ℝ, (∀ ℓ, mH ℓ < MH₁ ℓ) → (∀ ℓ, mH ℓ < MH₂ ℓ) →
        (∀ ℓ, RM < MH₁ ℓ) → (∀ ℓ, RM < MH₂ ℓ) → (∀ ℓ, 1 + cH₁ ℓ + cH₂ ℓ = 0) →
        (∀ ℓ, mH ℓ ^ 2 + cH₁ ℓ * MH₁ ℓ ^ 2 + cH₂ ℓ * MH₂ ℓ ^ 2 = 0) →
      ∃ δ > 0, ∃ R : ℝ, ∀ mγ Λ : ℝ, 0 < mγ → 0 < Λ → mγ < δ → R < Λ →
        (∃ D : Graded.Counterterms (Fin 3 ⊕ Fin n × Fin 3),
          Graded.IsRenormalizedThrough
            { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
            (Lepton.leptonFlavors
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              fun ℓ => ⟨mH ℓ, MH₁ ℓ, MH₂ ℓ, cH₁ ℓ, cH₂ ℓ⟩) D Graded.leptonRep 2) ∧
        ∀ D : Graded.Counterterms (Fin 3 ⊕ Fin n × Fin 3),
          Graded.IsRenormalizedThrough
            { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
            (Lepton.leptonFlavors
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              fun ℓ => ⟨mH ℓ, MH₁ ℓ, MH₂ ℓ, cH₁ ℓ, cH₂ ℓ⟩) D Graded.leptonRep 2 →
          (∃ s : ℝ × ℝ × ℝ, ThreeLoop.IsVPShareOnShell
            { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
            (Lepton.leptonFlavors
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              fun ℓ => ⟨mH ℓ, MH₁ ℓ, MH₂ ℓ, cH₁ ℓ, cH₂ ℓ⟩) D s) ∧
          ∀ s : ℝ × ℝ × ℝ, ThreeLoop.IsVPShareOnShell
            { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
            (Lepton.leptonFlavors
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              fun ℓ => ⟨mH ℓ, MH₁ ℓ, MH₂ ℓ, cH₁ ℓ, cH₂ ℓ⟩) D s →
          ∃ q₀ > 0, ∀ p' p : Fin 4 → ℝ, Minkowski.dot p' p' = -P₀.m ^ 2 →
            Minkowski.dot p p = -P₀.m ^ 2 → 0 < p' 0 → 0 < p 0 →
            0 < Minkowski.dot (p' - p) (p' - p) → Minkowski.dot (p' - p) (p' - p) < q₀ →
            (∃ V, Graded.IsFamilyVertexLimit
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Lepton.leptonFlavors
                { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
                fun ℓ => ⟨mH ℓ, MH₁ ℓ, MH₂ ℓ, cH₁ ℓ, cH₂ ℓ⟩) (dat D s)
              Sel 7 p' p V) ∧
            ∀ V, Graded.IsFamilyVertexLimit
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Lepton.leptonFlavors
                { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
                fun ℓ => ⟨mH ℓ, MH₁ ℓ, MH₂ ℓ, cH₁ ℓ, cH₂ ℓ⟩) (dat D s)
              Sel 7 p' p V →
              (∃ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F) ∧
              ∀ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F →
                ‖64 * (Real.pi : ℂ) ^ 6 * F.2 / (P₀.e : ℂ) ^ 6 - (A : ℂ)‖ < η

/-- The set (a) term of one heavy lepton: its fourth-order vacuum polarization in the photon
line. -/
noncomputable def setAHeavy (y : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (1 - x) * ThreeLoop.piHatFour (y ^ 2 * (x ^ 2 / (1 - x)))

/-- The chain of two one-loop bubbles with mass ratios `y` and `z`, in this order. -/
noncomputable def setBPair (y z : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (1 - x) * ThreeLoop.piHatTwo (y ^ 2 * (x ^ 2 / (1 - x))) *
    ThreeLoop.piHatTwo (z ^ 2 * (x ^ 2 / (1 - x)))

/-- The set (c) term of one heavy lepton: its bubble in the fourth-order vertex, without the
chains with the electron's bubble, which belong to the set (b). -/
noncomputable def setCHeavy (y : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (ThreeLoop.kappaFour x -
      2 * (1 - x) * ThreeLoop.piHatTwo (x ^ 2 / (1 - x))) *
    ThreeLoop.piHatTwo (y ^ 2 * (x ^ 2 / (1 - x)))

end QED.TotalProof

end
