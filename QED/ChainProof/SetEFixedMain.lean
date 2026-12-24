/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEAssemblyLimit
public import QED.ChainProof.SetEFixedLink
import QED.ChainProof.SetESplitMain

/-!
# (HE₆) from the ten family statements (route K, conditional)

* `splitLink`: the split of the level-`1` counterterms exists (`SetESplit.splitExists_reg`).
* `fixedLinkE_of_familyLinks`: the fixed link of set (e), **conditional** on the ten family
  statements `FamilyFixedLink P₀ f (a f)`.
* `isFormFactorPair_vertexSetE_pauli_limit_of_familyLinks`: the conclusion of (HE₆), **conditional**
  on the ten family statements and the regulator and assembly inputs of
  `SetEFam.isFormFactorPair_vertexSetE_pauli_limit_of_families`: the two limits `hmodel`, `hDR` of
  each family, the limits `hresM`, `hresD` of the summed remainders (one common value, not zero in
  general), the assembly identity and the master expansions.

`QED.ChainProof.SetEHeadline.isFormFactorPair_vertexSetE_pauli_limit` does not use the two
conditional theorems: it takes the counterterms of the ten families together
(`isFormFactorPair_vertexSetE_pauli_limit_of_diagLinks`).
-/

public section

open Complex Filter Topology
open QED.Polylog QED.ThreeLoop
open QED.WickModel (Params IsOnePI)

namespace QED.ChainProof.SetEFixed

open QED.ChainProof.SetERegLink (FixedLinkE)

/-- **(B0), the split link.** -/
theorem splitLink (P₀ : Params) (he : P₀.e ≠ 0) (hm : 0 < P₀.m) : SplitLink P₀ := by
  intro M₁ M₂ c₁ c₂ mγ Λ hM₁ hM₂ hPV₁ hPV₂ hmγ hΛ _ _ D hD s hs
  obtain ⟨-, -, x, ⟨hx, ht⟩, -⟩ :=
    SetESplit.splitExists_reg he hm hM₁ hM₂ hPV₁ hPV₂ hmγ hΛ hD hs
  refine ⟨x, hx, ht.trans ?_⟩
  simp [noLoopRemainder, Graded.Counterterms.withLevel]

/-- **The fixed link of set (e), conditional** on the ten family statements `h`. -/
theorem fixedLinkE_of_familyLinks (P₀ : Params) (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    {a : Fin 10 → ℝ → ℝ → ℝ} (h : ∀ f, FamilyFixedLink P₀ f (a f)) :
    FixedLinkE P₀ fun mγ Λ => ∑ f, a f mγ Λ :=
  fixedLinkE_of_families P₀ he (splitLink P₀ he hm) h

variable {l : Filter ℂ} {a : Fin 10 → ℝ → ℝ → ℝ} {fin : Fin 10 → ℝ}
  {rm : Fin 10 → ℝ → ℝ → ℂ} {rd dr : Fin 10 → ℂ → ℂ} {c : ℂ}
  {M : QED.ThreeLoopE.SetEMasters} {N : ℂ → ℂ}

/-- **(HE₆) from the ten family statements (conditional).** Hypotheses:
* `hfam`: the fixed link of each family, whose coefficient is `a f`; not proved family by family,
  see the module docstring;
* `hmodel`, `hDR`, `hresM`, `hresD`, `hasm`, `hM`: the inputs of
  `SetEFam.tendsto_sum_a1SixSetE_of_families`, whose docstring describes them and the data. The
  common value `c` of `hresM` and `hresD` is not zero in general.

The conclusion is that of the frozen (HE₆). -/
theorem isFormFactorPair_vertexSetE_pauli_limit_of_familyLinks [l.NeBot]
    (hl : l ≤ 𝓝[≠] (0 : ℂ)) (P₀ : Params) (hfam : ∀ f, FamilyFixedLink P₀ f (a f))
    (hmodel : ∀ f, Tendsto (fun r : ℝ × ℝ => (a f r.1 r.2 : ℂ) - rm f r.1 r.2)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (fin f : ℂ)))
    (hDR : ∀ f, Tendsto (fun ε : ℂ => dr f (4 - 2 * ε) - rd f (4 - 2 * ε)) l (𝓝 (fin f : ℂ)))
    (hresM : Tendsto (fun r : ℝ × ℝ => ∑ f, rm f r.1 r.2) (𝓝[>] 0 ×ˢ atTop) (𝓝 c))
    (hresD : Tendsto (fun ε : ℂ => ∑ f, rd f (4 - 2 * ε)) l (𝓝 c))
    (hasm : ∀ᶠ ε in l, ∑ f, dr f (4 - 2 * ε) = N ε * QED.ThreeLoopE.setECombination M ε)
    (hM : M.Expansions) (hN : ContinuousAt N 0) (hN0 : N 0 = 1)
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
  SetEFam.isFormFactorPair_vertexSetE_pauli_limit_of_families hl P₀
    (fixedLinkE_of_familyLinks P₀ he hm hfam) hmodel hDR hresM hresD hasm hM hN hN0 he hm η hη

end QED.ChainProof.SetEFixed

end
