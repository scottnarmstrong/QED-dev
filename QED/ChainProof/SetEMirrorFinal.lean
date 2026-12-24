/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtTotalMain
import QED.ChainProof.SetEMirrorDiag

/-! # (HE₆) from the diagrams of eight families (conditional): f3e, f3f by mirror symmetry -/

public section

open Complex Filter Topology QED.ThreeLoop
open QED.WickModel (Params IsOnePI)
open QED.ThreeLoopE (setEPhysicalMasters)
open QED.ChainProof.SetEFixed QED.ChainProof.SetECtProj

namespace QED.ChainProof.SetEMirror

/-- **(HE₆), conditional, with the family hypotheses for eight families.** This is
`isFormFactorPair_vertexSetE_pauli_limit_of_diagrams` with `hdiag`, `hmodel`, `hDR` asked only for
`f ≠ 4, 5`; the data of f3e (`4`) and f3f (`5`) are those of f3b (`1`) and f3d (`3`). All other
hypotheses are unchanged; the docstring of `isFormFactorPair_vertexSetE_pauli_limit_of_diagLinks`
says where they are proved. **`hresM` must therefore use f3e and f3f in the labelling of f3b and
f3d**: their remainders are those of f3b and f3d, which count twice. The same holds for `hresD` and
`hasm`. -/
theorem isFormFactorPair_vertexSetE_pauli_limit_of_eight {l : Filter ℂ}
    {a : Fin 10 → ℝ → ℝ → ℝ} {fin : Fin 10 → ℝ} {rm : Fin 10 → ℝ → ℝ → ℂ}
    {rd dr : Fin 10 → ℂ → ℂ} {c : ℂ} {N : ℂ → ℂ} [l.NeBot]
    (hl : l ≤ 𝓝[≠] (0 : ℂ)) (P₀ : Params)
    (ha : a 4 = a 1 ∧ a 5 = a 3) (hfin : fin 4 = fin 1 ∧ fin 5 = fin 3)
    (hrm : rm 4 = rm 1 ∧ rm 5 = rm 3) (hrd : rd 4 = rd 1 ∧ rd 5 = rd 3)
    (hdr : dr 4 = dr 1 ∧ dr 5 = dr 3)
    (hdiag : ∀ f, f ≠ 4 → f ≠ 5 → FamilyDiagLink P₀ f (a f))
    (hmodel : ∀ f, f ≠ 4 → f ≠ 5 → Tendsto (fun r : ℝ × ℝ => (a f r.1 r.2 : ℂ) - rm f r.1 r.2)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (fin f : ℂ)))
    (hDR : ∀ f, f ≠ 4 → f ≠ 5 → Tendsto (fun ε : ℂ => dr f (4 - 2 * ε) - rd f (4 - 2 * ε)) l
      (𝓝 (fin f : ℂ)))
    (hresM : Tendsto (fun r : ℝ × ℝ => ∑ f, rm f r.1 r.2 + ctCoeff P₀ r.1 r.2)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 c))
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
                  (QED.ThreeLoop.a1SixSetE : ℂ)‖ < η := by
  exact isFormFactorPair_vertexSetE_pauli_limit_of_diagrams hl P₀
    (familyDiagLink_of_eight P₀ hdiag ha.1 ha.2)
    (forall_of_eight hmodel (by simp [ha, hrm, hfin]) (by simp [ha, hrm, hfin]))
    (forall_of_eight hDR (by simp [hdr, hrd, hfin]) (by simp [hdr, hrd, hfin]))
    hresM hresD hasm h1 hN hN0 he hm η hη

end QED.ChainProof.SetEMirror

end
