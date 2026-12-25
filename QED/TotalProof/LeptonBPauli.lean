/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.VPChain.A1SixSetB
public import QED.Frozen.VPChain.IsVPChain
public import QED.TotalProof.LeptonShape
public import QED.TotalProof.LeptonLink
public import QED.TotalProof.LeptonBValue
import QED.ChainProof.SetCLinkShareTree
import QED.Frozen.Graded.FamilyVertexIsVPChainTwo
import QED.GradedProof.RPi4Reduce
import QED.GradedProof.X2Bridge
import QED.LeptonProof.HMAssemblyAux
import QED.Chain.VPChainSetB

/-!
# The set (b) Pauli coefficient with `n` heavy leptons

The diagrams whose photon line carries a chain of two one-loop bubbles, each of any of the `n + 1`
leptons, have the coefficient
`a1SixSetB + ∑_ℓ 2 setBPair(1, m/m_ℓ) + ∑_ℓ ∑_ℓ' setBPair(m/m_ℓ, m/m_ℓ')`
(`isOrderSevenPauliLimit_setB_lepton`).
-/

@[expose] public section

open Filter Topology
open scoped Real
open QED.WickModel (Params Contraction IsOnePI vacuumPolarizationLoop)
open QED.Lepton (Flavors HeavyLepton leptonFlavors)
open QED.Lepton.Proof.HM (hMass hCoeff auxParams auxWeight heavyPi0 auxMass)
open QED.GradedProof.RPi4 (regP heavyH)
open QED.GradedProof.X2 (hmParams)
open QED.TotalProof.LeptonLink (FixedLink RegLimitPV regFlavors)

namespace QED.TotalProof.LeptonB

variable {n : ℕ}

/-! ### The photon condition -/

/-- The heavy lepton's `Π(0)` is the sum of its three loop contributions. -/
theorem heavyPi0_eq (P : Params) (h : HeavyLepton) {X : ℝ} (h₁ : 1 + h.c₁ + h.c₂ = 0)
    (h₂ : h.m ^ 2 + h.c₁ * h.M₁ ^ 2 + h.c₂ * h.M₂ ^ 2 = 0) (hXm : X ^ 2 ≠ P.m ^ 2)
    (hX : ∀ j, hMass h j ^ 2 ≠ X ^ 2) :
    heavyPi0 P h X = ∑ j, hCoeff h j * piZero P.e (hMass h j) := by
  have e := QED.Lepton.Proof.HM.sum_auxWeight_loop P h₁ h₂ hXm hX (piZero P.e)
  simp only [smul_eq_mul] at e
  rw [← e]
  unfold heavyPi0
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [vacuumPolarizationLoop_zero_eq]
  rfl

/-- At a photon on shell, the counterterm is `Π(0)` of all flavours. -/
theorem delta3_eq_dOf {Q : Params} {H : Fin n → HeavyLepton} (hB : Base Q H)
    (h : QED.Lepton.IsPhotonOnShell Q (leptonFlavors Q H)) :
    Q.δ₃ = dOf Q.e (leptonFlavors Q H) := by
  have hok := QED.Lepton.Proof.HM.auxOK_of hB.hm hB.hH hB.hH₁ hB.hH₂ hB.hHPV₁ hB.hHPV₂
  have hgt := QED.Lepton.Proof.HM.auxGt_of hB.hm hB.hH hB.hH₁ hB.hH₂
  rw [(QED.Lepton.Proof.HM.isPhotonOnShell_leptonFlavors_iff Q hB.hm hB.hM₁ hB.hM₂ hB.hPV₁
    hB.hPV₂ hok hgt).1 h]
  unfold dOf
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · exact vacuumPolarizationLoop_zero_eq Q
  · refine Finset.sum_congr rfl fun ℓ _ => ?_
    exact heavyPi0_eq Q (H ℓ) (hB.hHPV₁ ℓ) (hB.hHPV₂ ℓ) (hok.hXm ℓ) (hok.hX ℓ)

/-! ### The fixed link of the graded vertex -/

/-- **The fixed link of set (b) with `n` heavy leptons.** -/
theorem fixedLink_setB (P₀ : Params) (mH : Fin n → ℝ) (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    (hmH : ∀ ℓ, P₀.m < mH ℓ) :
    FixedLink (fun C _ => IsOnePI C ∧ VPChain.IsVPChain 2 C) P₀ mH
      (bValue P₀.m mH) := by
  intro M₁ M₂ c₁ c₂ mγ Λ hM₁ hM₂ hPV₁ hPV₂ MH₁ MH₂ cH₁ cH₂ hMH₁ hMH₂ hHPV₁ hHPV₂ hmγ hΛ hmΛ
    hm2 D hD η hη
  set P := regP P₀ M₁ M₂ c₁ c₂ mγ Λ with hP
  set H := heavyH mH MH₁ MH₂ cH₁ cH₂ with hH
  set Q := hmParams P D with hQ
  have hB : Base Q H :=
    { hm := hm, hmγ := hmγ, hΛ := hΛ, he := he, hmγΛ := hmΛ, hmγm := hm2, hM₁ := hM₁, hM₂ := hM₂,
      hPV₁ := hPV₁, hPV₂ := hPV₂, hH := hmH, hH₁ := hMH₁, hH₂ := hMH₂, hHPV₁ := hHPV₁,
      hHPV₂ := hHPV₂ }
  obtain ⟨-, -, hph⟩ := GradedProof.X2.hm_conditions P H D hm hmγ hΛ hD
  have hδ : Q.δ₃ = dOf Q.e (leptonFlavors Q H) := delta3_eq_dOf hB hph
  have hlim : ∀ (p' p : Fin 4 → ℝ) (V : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ),
      Graded.IsFamilyVertexLimit P (leptonFlavors P H) D
        (fun C _ => IsOnePI C ∧ VPChain.IsVPChain 2 C) 7 p' p V ↔
      VPChain.IsVertexChainLimit 2 Q (leptonFlavors Q H) p' p V := by
    intro p' p V
    have hv : ∀ (ε : ℝ) (μ : Fin 4),
        Graded.familyVertex { P with ε := ε } (leptonFlavors P H) D
          (fun C _ => IsOnePI C ∧ VPChain.IsVPChain 2 C) 7 p' p μ =
        VPChain.vertexChain 2 { Q with ε := ε } (leptonFlavors Q H) p' p μ := by
      intro ε μ
      rw [ChainProof.SetCLink.familyVertex_params_congr (P := { P with ε := ε })
        (Q := { Q with ε := ε }) rfl rfl rfl rfl (leptonFlavors P H) D
        (fun C _ => IsOnePI C ∧ VPChain.IsVPChain 2 C) 7,
        Graded.familyVertex_isVPChain_two { Q with ε := ε } (leptonFlavors P H) D rfl]
      rfl
    unfold Graded.IsFamilyVertexLimit VPChain.IsVertexChainLimit
    simp only [hv]
  have hval : combValue Q H = bValue P₀.m mH mγ Λ M₁ M₂ MH₁ MH₂ := combValue_eq_bValue hB
  obtain ⟨q₀, hq₀, hfix⟩ := fixedLink_leptonFlavors hB hδ η hη
  refine ⟨q₀, hq₀, fun p' p hp' hp hp0' hp0 hq hqq => ?_⟩
  obtain ⟨⟨V, hV⟩, hall⟩ := hfix p' p hp' hp hp0' hp0 hq hqq
  refine ⟨⟨V, (hlim p' p V).2 hV⟩, fun W hW => ?_⟩
  obtain ⟨hex, hF⟩ := hall W ((hlim p' p W).1 hW)
  refine ⟨hex, fun F hF' => ?_⟩
  have h := hF F hF'
  rw [hval] at h
  exact h

/-! ### The regulator limit -/

theorem setBPair_one_one : setBPair 1 1 = VPChain.a1SixSetB := by
  have h := QED.Chain.integral_setB
  change _ = QED.Chain.aSetB
  rw [← h]
  unfold setBPair
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [one_pow, one_mul]
  change (1 - x) * QED.Chain.piHat (x ^ 2 / (1 - x)) * QED.Chain.piHat (x ^ 2 / (1 - x)) = _
  ring

/-- **The regulator limit of set (b) with `n` heavy leptons.** -/
theorem regLimit_setB (P₀ : Params) (mH : Fin n → ℝ) (hm : 0 < P₀.m)
    (hmH : ∀ ℓ, P₀.m < mH ℓ) :
    RegLimitPV (VPChain.a1SixSetB + ∑ ℓ, 2 * setBPair 1 (P₀.m / mH ℓ) +
      ∑ ℓ, ∑ ℓ', setBPair (P₀.m / mH ℓ) (P₀.m / mH ℓ')) (bValue P₀.m mH) := by
  have hmH0 : ∀ ℓ, 0 < mH ℓ := fun ℓ => hm.trans (hmH ℓ)
  have hy : ∀ ℓ, 0 ≤ P₀.m / mH ℓ ∧ P₀.m / mH ℓ ≤ 1 := fun ℓ =>
    ⟨(div_pos hm (hmH0 ℓ)).le, (div_le_one (hmH0 ℓ)).2 (hmH ℓ).le⟩
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have h11 : (1 : ℝ) ≤ 1 := le_rfl
  have hee : ChainProof.RegLink.RegLimitPV (setBPair 1 1) (fun mγ Λ M₁ M₂ =>
      bbT (mγ / P₀.m) (Λ / P₀.m) 1 1 (M₁ / P₀.m) (M₂ / P₀.m) (M₁ / P₀.m) (M₂ / P₀.m)) := by
    intro η hη
    obtain ⟨R, h⟩ := regLimitPVTwo_bbT hm hm hm h01 h11 h01 h11 η hη
    exact ⟨R, fun M₁ M₂ h1 h2 hne => h M₁ M₂ M₁ M₂ h1 h2 hne h1 h2 hne⟩
  have T1 := LeptonLink.RegLimitPV.of_electron (n := n) hee
  have T2 := LeptonLink.RegLimitPV.sum (n := n) Finset.univ fun ℓ (_ : ℓ ∈ Finset.univ) =>
    (LeptonLink.RegLimitPV.of_electron_heavy ℓ (regLimitPVTwo_bbT hm hm (hmH0 ℓ) h01 h11
      (hy ℓ).1 (hy ℓ).2)).const_mul 2
  have T3 := LeptonLink.RegLimitPV.sum (n := n) Finset.univ fun ℓ (_ : ℓ ∈ Finset.univ) =>
    LeptonLink.RegLimitPV.sum (n := n) Finset.univ fun ℓ' (_ : ℓ' ∈ Finset.univ) =>
      LeptonLink.RegLimitPV.of_heavy_heavy ℓ ℓ' (regLimitPVTwo_bbT hm (hmH0 ℓ) (hmH0 ℓ')
        (hy ℓ).1 (hy ℓ).2 (hy ℓ').1 (hy ℓ').2)
  have h := (T1.add T2).add T3
  rw [setBPair_one_one] at h
  exact h

/-! ### The coefficient -/

/-- **Set (b) with `n` heavy leptons**: the diagrams with a chain of two one-loop bubbles in the
photon line have the coefficient
`a1SixSetB + ∑_ℓ 2 setBPair(1, m/m_ℓ) + ∑_ℓ ∑_ℓ' setBPair(m/m_ℓ, m/m_ℓ')`. -/
theorem isOrderSevenPauliLimit_setB_lepton (P₀ : Params) (mH : Fin n → ℝ) (he : P₀.e ≠ 0)
    (hm : 0 < P₀.m) (hmH : ∀ ℓ, P₀.m < mH ℓ) :
    ThreeLoop.IsOrderSevenPauliLimit P₀ mH (fun C _ => IsOnePI C ∧ VPChain.IsVPChain 2 C)
      (VPChain.a1SixSetB + ∑ ℓ, 2 * setBPair 1 (P₀.m / mH ℓ) +
        ∑ ℓ, ∑ ℓ', setBPair (P₀.m / mH ℓ) (P₀.m / mH ℓ')) :=
  LeptonLink.pauli_limit_of_links _ _ P₀ mH (fixedLink_setB P₀ mH he hm hmH)
    (regLimit_setB P₀ mH hm hmH) he hm hmH

end QED.TotalProof.LeptonB

end
