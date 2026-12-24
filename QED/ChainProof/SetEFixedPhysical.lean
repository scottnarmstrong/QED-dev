/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEFixedMain
public import QED.ThreeLoopE.SetEMastersPhysicalRemaining

/-!
# (HE₆) from the ten family statements at the physical masters (route K, conditional)

`isFormFactorPair_vertexSetE_pauli_limit_of_physicalMasters` is
`isFormFactorPair_vertexSetE_pauli_limit_of_familyLinks` at `QED.ThreeLoopE.setEPhysicalMasters`.
The seventeen expansions are replaced by one input about these masters, the value of `I₁`
(`QED.ThreeLoopE.setEPhysicalMasters_expansions_of_I1`).

The theorem is **conditional**: the ten family statements, the limits `hmodel` and `hDR` of each
family, the limits `hresM` and `hresD` of the summed remainders, the assembly identity `hasm` and
the value `h1` are hypotheses. The common value of `hresM` and `hresD` is not zero in general.

`QED.ChainProof.SetEHeadline.isFormFactorPair_vertexSetE_pauli_limit` has none of these hypotheses.
Its proof does not use the theorem of this file: it takes the counterterms of the ten families
together (`QED.ChainProof.SetEFixed.isFormFactorPair_vertexSetE_pauli_limit_of_diagLinks`).
-/

public section

open Complex Filter Topology
open QED.Polylog QED.ThreeLoop
open QED.WickModel (Params IsOnePI)

namespace QED.ChainProof.SetEFixed

open QED.ThreeLoopE (setEPhysicalMasters)

variable {l : Filter ℂ} {a : Fin 10 → ℝ → ℝ → ℝ} {fin : Fin 10 → ℝ}
  {rm : Fin 10 → ℝ → ℝ → ℂ} {rd dr : Fin 10 → ℂ → ℂ} {c : ℂ}
  {N : ℂ → ℂ}

/-- **(HE₆) from the ten family statements, at the physical masters (conditional).** Hypotheses:
* `hfam`: the fixed link of each family, whose coefficient is `a f`;
* `hmodel`, `hDR`: the model-side and dimensional limits of the families, described at
  `SetEFam.tendsto_sum_a1SixSetE_of_families`;
* `hresM`, `hresD`: the sums of the remainders `rm f` and `rd f` tend to one common finite value
  `c`, not zero in general (scheme comparison);
* `hasm`: the assembly identity, with the physical masters;
* `h1`: the value at `0` of the finite master `I₁`, proved in `QED.ThreeLoopE.i1PInt_zero`. -/
theorem isFormFactorPair_vertexSetE_pauli_limit_of_physicalMasters [l.NeBot]
    (hl : l ≤ 𝓝[≠] (0 : ℂ)) (P₀ : Params) (hfam : ∀ f, FamilyFixedLink P₀ f (a f))
    (hmodel : ∀ f, Tendsto (fun r : ℝ × ℝ => (a f r.1 r.2 : ℂ) - rm f r.1 r.2)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (fin f : ℂ)))
    (hDR : ∀ f, Tendsto (fun ε : ℂ => dr f (4 - 2 * ε) - rd f (4 - 2 * ε)) l (𝓝 (fin f : ℂ)))
    (hresM : Tendsto (fun r : ℝ × ℝ => ∑ f, rm f r.1 r.2) (𝓝[>] 0 ×ˢ atTop) (𝓝 c))
    (hresD : Tendsto (fun ε : ℂ => ∑ f, rd f (4 - 2 * ε)) l (𝓝 c))
    (hasm : ∀ᶠ ε in l, ∑ f, dr f (4 - 2 * ε) =
      N ε * QED.ThreeLoopE.setECombination setEPhysicalMasters ε)
    (h1 : QED.ThreeLoopE.i1PInt 0 = QED.ThreeLoopE.setELaurentI1 0)
    (hN : ContinuousAt N 0) (hN0 : N 0 = 1)
    (he : P₀.e ≠ 0) (hm : 0 < P₀.m) (η : ℝ) (hη : 0 < η) :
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
          (∃ s : ℝ × ℝ × ℝ, IsVPShareOnShell
            { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
            (Lepton.leptonFlavors
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)) D s) ∧
          ∀ s : ℝ × ℝ × ℝ, IsVPShareOnShell
            { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
            (Lepton.leptonFlavors
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)) D s →
          ∃ q₀ > 0, ∀ p' p : Fin 4 → ℝ, Minkowski.dot p' p' = -P₀.m ^ 2 →
            Minkowski.dot p p = -P₀.m ^ 2 → 0 < p' 0 → 0 < p 0 →
            0 < Minkowski.dot (p' - p) (p' - p) → Minkowski.dot (p' - p) (p' - p) < q₀ →
            (∃ V, Graded.IsFamilyVertexLimit
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Lepton.leptonFlavors
                { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
                (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)) (noLoopRemainder D s)
              (fun C _ => IsOnePI C ∧ IsOpenLineOnly C) 7 p' p V) ∧
            ∀ V, Graded.IsFamilyVertexLimit
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Lepton.leptonFlavors
                { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
                (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)) (noLoopRemainder D s)
              (fun C _ => IsOnePI C ∧ IsOpenLineOnly C) 7 p' p V →
              (∃ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F) ∧
              ∀ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F →
                ‖64 * (Real.pi : ℂ) ^ 6 * F.2 / (P₀.e : ℂ) ^ 6 -
                  (QED.ThreeLoop.a1SixSetE : ℂ)‖ < η :=
  isFormFactorPair_vertexSetE_pauli_limit_of_familyLinks hl P₀ hfam hmodel hDR hresM hresD hasm
    (QED.ThreeLoopE.setEPhysicalMasters_expansions_of_I1 h1) hN hN0 he hm η hη

end QED.ChainProof.SetEFixed

end
