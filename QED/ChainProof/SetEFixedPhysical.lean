/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEFixedMain
public import QED.ThreeLoopE.SetEMastersPhysicalExpansions
public import QED.ThreeLoopE.SetEMastersI4PlanP1Value

/-!
# (HE₆) from the ten family statements at the physical masters (route K, conditional)

`isFormFactorPair_vertexSetE_pauli_limit_of_physicalMasters` is
`isFormFactorPair_vertexSetE_pauli_limit_of_familyLinks` at `QED.ThreeLoopE.setEPhysicalMasters`.
The seventeen expansions are replaced by the five inputs about these masters that are still open.
The first Taylor coefficient of `I₄` is `QED.ThreeLoopE.iteratedDeriv_one_i4PInt_zero`.
-/

public section

open Complex Filter Topology
open QED.Polylog QED.ThreeLoop
open QED.WickModel (Params IsOnePI)

namespace QED.ChainProof.SetEFixed

open QED.ThreeLoopE (setEPhysicalMasters)

variable {n : ℕ} {l : Filter ℂ} {a : Fin 10 → ℝ → ℝ → ℝ} {fin : Fin 10 → ℝ}
  {res : Fin 10 → (Fin n → ℂ) → ℂ} {unit : ℝ → ℝ → Fin n → ℂ} {unitDR : ℂ → Fin n → ℂ}
  {dr : Fin 10 → ℂ → ℂ} {N : ℂ → ℂ}

/-- **(HE₆) from the ten family statements, at the physical masters (conditional).** Open
obligations:
* `hfam`: the fixed link of each family, whose coefficient is `a f`;
* `hmodel`, `hDR`, `hres`: the regulator limits and residuals of the families, described at
  `SetEFam.tendsto_sum_a1SixSetE_of_families`;
* `hasm`: the assembly identity, with the physical masters;
* `h1`: the value at `0` of the finite master `I₁`;
* `h4'`: the second Taylor coefficient of the finite factor of `I₄`;
* `h6`, `h7'`: the integration-by-parts relations of `I₆`, `I₇`;
* `h7`: the derivative at `0` of the dotted companion of `I₇`. -/
theorem isFormFactorPair_vertexSetE_pauli_limit_of_physicalMasters [l.NeBot]
    (hl : l ≤ 𝓝[≠] (0 : ℂ)) (P₀ : Params) (hfam : ∀ f, FamilyFixedLink P₀ f (a f))
    (hmodel : ∀ f, Tendsto (fun r : ℝ × ℝ => (a f r.1 r.2 : ℂ) - res f (unit r.1 r.2))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (fin f : ℂ)))
    (hDR : ∀ f, Tendsto (fun ε : ℂ => dr f (4 - 2 * ε) - res f (unitDR (4 - 2 * ε))) l
      (𝓝 (fin f : ℂ)))
    (hres : ∀ u : Fin n → ℂ, ∑ f, res f u = 0)
    (hasm : ∀ᶠ ε in l, ∑ f, dr f (4 - 2 * ε) =
      N ε * QED.ThreeLoopE.setECombination setEPhysicalMasters ε)
    (h1 : QED.ThreeLoopE.i1PInt 0 = QED.ThreeLoopE.setELaurentI1 0)
    (h4' : iteratedDeriv 2 QED.ThreeLoopE.i4PInt 0 / 2 = QED.ThreeLoopE.i4P2)
    (h6 : setEPhysicalMasters.I6Rel QED.ThreeLoopE.setEI6F)
    (h7 : deriv QED.ThreeLoopE.setEI7F 0 = QED.ThreeLoopE.setEI7F1)
    (h7' : setEPhysicalMasters.I7Rel QED.ThreeLoopE.setEI7F)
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
  isFormFactorPair_vertexSetE_pauli_limit_of_familyLinks hl P₀ hfam hmodel hDR hres hasm
    (QED.ThreeLoopE.setEPhysicalMasters_expansions_of_open_inputs h1
      QED.ThreeLoopE.iteratedDeriv_one_i4PInt_zero h4' h6 h7 h7') hN hN0 he hm η hη

end QED.ChainProof.SetEFixed

end
