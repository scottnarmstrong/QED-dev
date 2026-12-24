/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtTotalMain
import QED.ChainProof.SetEAssemblyLimit
import QED.ChainProof.SetEMirrorDiag
import QED.ChainProof.SetEMirrorFinal

/-!
# (HE₆) from one comparison of the two schemes (conditional)

* `tendsto_remainders_of_cross`: the cross statement (model remainders minus dimensional
  remainders tend to `0`) and the dimensional side give both remainder limits, with the common
  value `a1SixSetE - ∑ f, fin f`.
* `isFormFactorPair_vertexSetE_pauli_limit_of_cross`: the conditional final theorem with the cross
  statement in place of the two remainder hypotheses.
-/

public section

open Complex Filter Topology QED.ThreeLoop
open QED.WickModel (Params IsOnePI)
open QED.ThreeLoopE (setEPhysicalMasters)
open QED.ChainProof.SetEFixed QED.ChainProof.SetECtProj

namespace QED.ChainProof.SetECross

/-- **The cross statement gives both remainder limits.** The families are indexed by any finite
type and `ct` is any function of the photon regulators. `hDR`, `hasm`, `h1`, `hN`, `hN0` fix the
limit of the dimensional remainders; `hcross` carries it over to the model side. -/
theorem tendsto_remainders_of_cross {ι : Type*} [Fintype ι] {l : Filter ℂ} [l.NeBot]
    {fin : ι → ℝ} {rm : ι → ℝ → ℝ → ℂ} {ct : ℝ → ℝ → ℂ} {rd dr : ι → ℂ → ℂ} {N : ℂ → ℂ}
    (hl : l ≤ 𝓝[≠] (0 : ℂ))
    (hcross : Tendsto
      (fun z : (ℝ × ℝ) × ℂ =>
        (∑ f, rm f z.1.1 z.1.2 + ct z.1.1 z.1.2) - ∑ f, rd f (4 - 2 * z.2))
      ((𝓝[>] 0 ×ˢ atTop) ×ˢ l) (𝓝 0))
    (hDR : ∀ f, Tendsto (fun ε : ℂ => dr f (4 - 2 * ε) - rd f (4 - 2 * ε)) l (𝓝 (fin f : ℂ)))
    (hasm : ∀ᶠ ε in l, ∑ f, dr f (4 - 2 * ε) =
      N ε * QED.ThreeLoopE.setECombination setEPhysicalMasters ε)
    (h1 : QED.ThreeLoopE.i1PInt 0 = QED.ThreeLoopE.setELaurentI1 0)
    (hN : ContinuousAt N 0) (hN0 : N 0 = 1) :
    Tendsto (fun r : ℝ × ℝ => ∑ f, rm f r.1 r.2 + ct r.1 r.2) (𝓝[>] 0 ×ˢ atTop)
        (𝓝 ((QED.ThreeLoop.a1SixSetE : ℂ) - ∑ f, (fin f : ℂ))) ∧
      Tendsto (fun ε : ℂ => ∑ f, rd f (4 - 2 * ε)) l
        (𝓝 ((QED.ThreeLoop.a1SixSetE : ℂ) - ∑ f, (fin f : ℂ))) := by
  have hv : Tendsto (fun ε : ℂ => ∑ f, dr f (4 - 2 * ε)) l
      (𝓝 (QED.ThreeLoop.a1SixSetE : ℂ)) := by
    rw [← SetEFam.a1SixSetE_eq]
    exact (((QED.ThreeLoopE.setEPhysicalMasters_expansions_of_I1 h1).tendsto_mul hN hN0).mono_left
      hl).congr' (hasm.mono fun _ h => h.symm)
  have hD : Tendsto (fun ε : ℂ => ∑ f, rd f (4 - 2 * ε)) l
      (𝓝 ((QED.ThreeLoop.a1SixSetE : ℂ) - ∑ f, (fin f : ℂ))) := by
    refine (hv.sub (tendsto_finsetSum Finset.univ fun f _ => hDR f)).congr fun ε => ?_
    rw [Finset.sum_sub_distrib, sub_sub_cancel]
  refine ⟨?_, hD⟩
  have hM := hcross.add (hD.comp tendsto_snd)
  simp only [Function.comp_apply, sub_add_cancel, zero_add] at hM
  rw [← map_fst_prod (𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ)) l]
  exact tendsto_map'_iff.2 hM

/-- **(HE₆), conditional, with one comparison of the two schemes.** This is
`SetEMirror.isFormFactorPair_vertexSetE_pauli_limit_of_eight` with `hcross` in place of `hresM` and
`hresD`, and without the constant `c`. All other hypotheses are unchanged; in particular the
remainders of f3e (`4`) and f3f (`5`) are those of f3b (`1`) and f3d (`3`).

**`hcross` is a hypothesis here.** For the data of
`QED.ChainProof.SetEHeadline.isFormFactorPair_vertexSetE_pauli_limit` it is proved in
`QED.ChainProof.SetECrossDom.tendsto_cross`, from one dominated density. Given the other hypotheses
it is as strong as the conclusion: by `hmodel`, `hDR` and the assembly hypotheses it holds if and
only if `∑ f, a f mγ Λ + ctCoeff P₀ mγ Λ` tends to `a1SixSetE`. It says that the model remainders
with the counterterms and the dimensional remainders have the same limit. -/
theorem isFormFactorPair_vertexSetE_pauli_limit_of_cross {l : Filter ℂ}
    {a : Fin 10 → ℝ → ℝ → ℝ} {fin : Fin 10 → ℝ} {rm : Fin 10 → ℝ → ℝ → ℂ}
    {rd dr : Fin 10 → ℂ → ℂ} {N : ℂ → ℂ} [l.NeBot]
    (hl : l ≤ 𝓝[≠] (0 : ℂ)) (P₀ : Params)
    (ha : a 4 = a 1 ∧ a 5 = a 3) (hfin : fin 4 = fin 1 ∧ fin 5 = fin 3)
    (hrm : rm 4 = rm 1 ∧ rm 5 = rm 3) (hrd : rd 4 = rd 1 ∧ rd 5 = rd 3)
    (hdr : dr 4 = dr 1 ∧ dr 5 = dr 3)
    (hdiag : ∀ f, f ≠ 4 → f ≠ 5 → FamilyDiagLink P₀ f (a f))
    (hmodel : ∀ f, f ≠ 4 → f ≠ 5 → Tendsto (fun r : ℝ × ℝ => (a f r.1 r.2 : ℂ) - rm f r.1 r.2)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (fin f : ℂ)))
    (hDR : ∀ f, f ≠ 4 → f ≠ 5 → Tendsto (fun ε : ℂ => dr f (4 - 2 * ε) - rd f (4 - 2 * ε)) l
      (𝓝 (fin f : ℂ)))
    (hcross : Tendsto
      (fun z : (ℝ × ℝ) × ℂ =>
        (∑ f, rm f z.1.1 z.1.2 + ctCoeff P₀ z.1.1 z.1.2) - ∑ f, rd f (4 - 2 * z.2))
      ((𝓝[>] 0 ×ˢ atTop) ×ˢ l) (𝓝 0))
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
  have hDR' : ∀ f, Tendsto (fun ε : ℂ => dr f (4 - 2 * ε) - rd f (4 - 2 * ε)) l
      (𝓝 (fin f : ℂ)) :=
    SetEMirror.forall_of_eight hDR (by simp [hdr, hrd, hfin]) (by simp [hdr, hrd, hfin])
  obtain ⟨hresM, hresD⟩ := tendsto_remainders_of_cross (rm := rm)
    (ct := fun mγ Λ => (ctCoeff P₀ mγ Λ : ℂ)) hl hcross hDR' hasm h1 hN hN0
  exact SetEMirror.isFormFactorPair_vertexSetE_pauli_limit_of_eight hl P₀ ha hfin hrm hrd hdr
    hdiag hmodel hDR hresM hresD hasm h1 hN hN0 he hm η hη

end QED.ChainProof.SetECross

end
