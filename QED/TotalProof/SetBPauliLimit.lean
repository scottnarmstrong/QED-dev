/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.Graded.IsFamilyVertexLimit
public import QED.Frozen.Graded.IsRenormalizedThrough
public import QED.Frozen.Graded.LeptonRep
public import QED.Frozen.Lepton.LeptonFlavors
public import QED.Frozen.OneLoop.IsFormFactorPair
public import QED.Frozen.VPChain.A1SixSetB
public import QED.Frozen.VPChain.IsVPChain

import QED.ChainProof.RegLink
import QED.ChainProof.SetCLinkShareTree
import QED.Frozen.Graded.FamilyVertexIsVPChainTwo
import QED.Frozen.Lepton.IsPhotonOnShellLeptonFlavorsZeroIff
import QED.Frozen.VPChain.VertexChainTwoPauliLimit
import QED.GradedProof.RPi4Reduce
import QED.GradedProof.X2Bridge
import QED.LeptonProof.EmbedRelabel

/-!
# The graded set (b) Pauli limit

The graded set (b) vertex agrees with the two-insertion vacuum-polarization chain
at the level-zero counterterms and with the electron-block flavours relabelled.
-/

public section

open QED.WickModel (Params Contraction IsOnePI)
open QED.ChainProof.RegLink (regParams regFlavors)
open QED.GradedProof.X2 (hmParams)

namespace QED.TotalProof

private theorem onePIFamilyFunction₂_setB_relabel (P : Params) {F G : Type}
    [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G] (e : F ≃ G)
    (Φ : Lepton.Flavors F) (Ψ : Lepton.Flavors G)
    (hmass : ∀ f, Ψ.mass (e f) = Φ.mass f)
    (hcoeff : ∀ f, Ψ.coeff (e f) = Φ.coeff f) (hopen : e Φ.openLine = Ψ.openLine)
    (nf nA : ℕ)
    (Fam : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction nf nA κ → Prop) (K : ℕ) :
    Lepton.onePIFamilyFunction₂ P Φ nf nA Fam K =
      Lepton.onePIFamilyFunction₂ P Ψ nf nA Fam K := by
  funext pOut pIn kIn αOut βIn μ
  simp only [Lepton.onePIFamilyFunction₂,
    Lepton.Proof.contractionValue₂_relabel e hopen P hmass hcoeff]

private theorem familyVertex_setB_eq_vertexChain_two
    (P₀ : Params) (M₁ M₂ c₁ c₂ mγ Λ ε : ℝ)
    (D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3)) (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    Graded.familyVertex { regParams P₀ M₁ M₂ c₁ c₂ mγ Λ with ε := ε }
        (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D
        (fun C _ => IsOnePI C ∧ VPChain.IsVPChain 2 C) 7 p' p μ =
      VPChain.vertexChain 2 { hmParams (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ) D with ε := ε }
        ⟨![P₀.m, M₁, M₂], ![1, c₁, c₂], 0⟩ p' p μ := by
  let P := regParams P₀ M₁ M₂ c₁ c₂ mγ Λ
  let Q : Params := { hmParams P D with ε := ε }
  let Φ := regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ
  let Ψ : Lepton.Flavors (Fin 3) := ⟨![P₀.m, M₁, M₂], ![1, c₁, c₂], 0⟩
  change Graded.familyVertex { P with ε := ε } Φ D
    (fun C _ => IsOnePI C ∧ VPChain.IsVPChain 2 C) 7 p' p μ = VPChain.vertexChain 2 Q Ψ p' p μ
  rw [ChainProof.SetCLink.familyVertex_params_congr
    (P := { P with ε := ε }) (Q := Q) rfl rfl rfl rfl Φ D
    (fun C _ => IsOnePI C ∧ VPChain.IsVPChain 2 C) 7,
    Graded.familyVertex_isVPChain_two Q Φ D rfl]
  let e := Lepton.Proof.leptonFlavorsZeroEquiv
  have hmass : ∀ f, Ψ.mass (e f) = Φ.mass f := by
    rintro (i | ⟨j, _⟩)
    · rfl
    · exact j.elim0
  have hcoeff : ∀ f, Ψ.coeff (e f) = Φ.coeff f := by
    rintro (i | ⟨j, _⟩)
    · rfl
    · exact j.elim0
  unfold VPChain.vertexChain
  rw [onePIFamilyFunction₂_setB_relabel Q e Φ Ψ hmass hcoeff rfl]

private theorem isFamilyVertexLimit_setB_iff (P₀ : Params) (M₁ M₂ c₁ c₂ mγ Λ : ℝ)
    (D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3)) (p' p : Fin 4 → ℝ)
    (V : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    Graded.IsFamilyVertexLimit (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
      (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D (fun C _ => IsOnePI C ∧ VPChain.IsVPChain 2 C)
      7 p' p V ↔
      VPChain.IsVertexChainLimit 2 (hmParams (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ) D)
        ⟨![P₀.m, M₁, M₂], ![1, c₁, c₂], 0⟩ p' p V := by
  have hEntry (μ i j : Fin 4) :
      (fun ε => Graded.familyVertex { regParams P₀ M₁ M₂ c₁ c₂ mγ Λ with ε := ε }
        (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D (fun C _ => IsOnePI C ∧ VPChain.IsVPChain 2 C)
        7 p' p μ i j) =
      (fun ε => VPChain.vertexChain 2
        { hmParams (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ) D with ε := ε }
        ⟨![P₀.m, M₁, M₂], ![1, c₁, c₂], 0⟩ p' p μ i j) := by
    funext ε
    rw [familyVertex_setB_eq_vertexChain_two]
  unfold Graded.IsFamilyVertexLimit VPChain.IsVertexChainLimit
  simp only [hEntry]

/-- The sixth-order set (b) Pauli coefficient from the graded vertex. The regulator thresholds
come from the two-insertion chain limit (HC₃) in
`QED/Frozen/VPChain/VertexChainTwoPauliLimit.lean`. Graded renormalization through order
`e⁴` supplies the on-shell conditions at the level-zero counterterms of the chain model. -/
theorem isFormFactorPair_vertexSetB_graded_pauli_limit (P₀ : Params) (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    (η : ℝ) (hη : 0 < η) :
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
              (fun C _ => IsOnePI C ∧ VPChain.IsVPChain 2 C) 7 p' p V) ∧
            ∀ V, Graded.IsFamilyVertexLimit
              { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
              (Lepton.leptonFlavors
                { P₀ with M₁ := M₁, M₂ := M₂, c₁ := c₁, c₂ := c₂, mγ := mγ, Λ := Λ }
                (Fin.elim0 : Fin 0 → Lepton.HeavyLepton)) D
              (fun C _ => IsOnePI C ∧ VPChain.IsVPChain 2 C) 7 p' p V →
              (∃ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F) ∧
              ∀ F : ℂ × ℂ, QED.OneLoop.IsFormFactorPair P₀.e P₀.m p' p V F →
                ‖64 * (Real.pi : ℂ) ^ 6 * F.2 / (P₀.e : ℂ) ^ 6 - (VPChain.a1SixSetB : ℂ)‖ < η := by
  obtain ⟨RM, hRM⟩ := VPChain.isFormFactorPair_vertexChain_two_pauli_limit P₀ he hm η hη
  refine ⟨RM, ?_⟩
  intro M₁ M₂ c₁ c₂ hM₁ hM₂ hRM₁ hRM₂ hPV₁ hPV₂
  obtain ⟨δ, hδ, R, hR⟩ := hRM M₁ M₂ c₁ c₂ hM₁ hM₂ hRM₁ hRM₂ hPV₁ hPV₂
  refine ⟨δ, hδ, R, ?_⟩
  intro mγ Λ hmγ hΛ hmγδ hRΛ
  let P := regParams P₀ M₁ M₂ c₁ c₂ mγ Λ
  let H : Fin 0 → Lepton.HeavyLepton := Fin.elim0
  refine ⟨GradedProof.RPi4.exists_renormalized P H he hm hmγ hΛ hM₁ hM₂
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) hPV₁ hPV₂
    (fun i => i.elim0) (fun i => i.elim0), ?_⟩
  intro D hD
  obtain ⟨hElectron, hCharge, hPhoton⟩ := GradedProof.X2.hm_conditions P H D hm hmγ hΛ hD
  have hPhotonT1 := (Lepton.isPhotonOnShell_leptonFlavors_zero_iff (hmParams P D) H
    hm hM₁ hM₂ hPV₁ hPV₂).1 hPhoton
  obtain ⟨q₀, hq₀, hPair⟩ := (hR mγ Λ hmγ hΛ hmγδ hRΛ).2
    (P.e ^ 2 * D.d₁ (Sum.inl 0) 0) (P.e ^ 2 * D.d₂ (Sum.inl 0) 0)
    (P.e ^ 2 * D.dm (Sum.inl 0) 0) (P.e ^ 2 * D.d₃ 0) hElectron hCharge hPhotonT1
  refine ⟨q₀, hq₀, ?_⟩
  intro p' p hp' hp hp'₀ hp₀ hq hq_lt
  obtain ⟨⟨V, hV⟩, hF⟩ := hPair p' p hp' hp hp'₀ hp₀ hq hq_lt
  have hLimit := isFamilyVertexLimit_setB_iff P₀ M₁ M₂ c₁ c₂ mγ Λ D p' p
  exact ⟨⟨V, (hLimit V).2 hV⟩, fun W hW => hF W ((hLimit W).1 hW)⟩

end QED.TotalProof
