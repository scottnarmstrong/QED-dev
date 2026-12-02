/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardParamWardExpansion
import QED.ChainProof.SetDWardParamFiniteLimit

/-! # The regulator-free Ward expressions per loop mass -/

public section

open Complex Filter Set
open scoped Topology
open QED.WickModel (Params)
open QED.ChainProof.SetDNest
open QED.TwoLoop

namespace QED.ChainProof.SetDWard

/-- The box derivative with the external factors and indices, before the flavour weight. -/
@[expose] noncomputable def sdFlavourDerivative (P : Params) (m M : ℝ)
    (p q v : Fin 4 → ℝ) (α β : Fin 4) (G : SetDSpinMatrix) (ℓ : Fin 3 → Fin 4 → ℝ) : ℂ :=
  ∑ u₁, ∑ u₀, ∑ u₂, sdExterior P m p q ℓ ![u₀, u₁, u₂] α β *
    sdWardBoxesDeriv M P.ε q v ℓ ![u₀, u₁, u₂] G

/-- The explicit fixed-regulator Ward remainder before the flavour weight. -/
@[expose] noncomputable def sdFlavourRemainder (P : Params) (m M : ℝ)
    (p q v : Fin 4 → ℝ) (α β : Fin 4) (ℓ : Fin 3 → Fin 4 → ℝ) : ℂ :=
  ∑ u₁, ∑ u₀, ∑ u₂, sdExterior P m p q ℓ ![u₀, u₁, u₂] α β *
    sdWardRemainderDeriv M P.ε q v ℓ ![u₀, u₁, u₂]

/-- The per-flavour sum of derivative-form Feynman values. -/
@[expose] noncomputable def sdParamFlavourDerivative (mγ Λ m M : ℝ)
    (p q v : Fin 4 → ℝ) (α β : Fin 4) (G : SetDSpinMatrix) : ℂ :=
  ∑ u₁, ∑ u₀, ∑ u₂, ∑ o : Bool, ∑ g : Fin 3,
    sdParamDerivGapValue o g mγ Λ m M p q v false ![u₀, u₁, u₂] G α β 1

/-- The finite limit of the remainder with its overall imaginary regulator factor removed. -/
@[expose] noncomputable def sdParamFlavourRemainder (mγ Λ m M : ℝ)
    (p q v : Fin 4 → ℝ) (α β : Fin 4) : ℂ :=
  ∑ u₁, ∑ u₀, ∑ u₂, ∑ o : Bool, ∑ g : Fin 3,
    (sdParamDerivGapValue o g mγ Λ m M p q v true ![u₀, u₁, u₂] (Dirac.slash q) α β 1 +
      sdParamGapValue o g mγ Λ m M p q v true none 0 ![u₀, u₁, u₂]
        (sdParamGammas o g ![u₀, u₁, u₂] (Dirac.slash v)) α β 1)

private theorem sd_paramDerivGap_integrable_limit (o : Bool) (g : Fin 3)
    (mγ Λ m M : ℝ) (p' p v : Fin 4 → ℝ) (masked : Bool)
    (u : Fin 3 → Fin 4) (G : SetDSpinMatrix) (α β : Fin 4) (K : ℂ)
    (hm : 0 < m) (hmγ : 0 < mγ) (hΛ : mγ ≤ Λ) (hM : 0 < M)
    (hp' : Minkowski.dot p' p' = -m ^ 2) (hp : Minkowski.dot p p = -m ^ 2)
    (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p)) :
    (∀ ε : ℝ, 0 < ε → jointEnergyFirstIntegrable 3 (fun ℓ =>
      sdParamDerivGapKernel o g mγ Λ m M ε p (p' - p) v masked ℓ u G α β K)) ∧
    Tendsto (fun ε : ℝ => jointEnergyFirstIntegral 3 (fun ℓ =>
      sdParamDerivGapKernel o g mγ Λ m M ε p (p' - p) v masked ℓ u G α β K))
      (𝓝[>] 0) (𝓝 (sdParamDerivGapValue o g mγ Λ m M p (p' - p) v masked u G α β K)) := by
  unfold sdParamDerivGapKernel sdParamDerivGapValue
  apply sd_paramFiniteSum_integrable_limit
  intro j _
  apply sd_paramFiniteSum_integrable_limit
  intro bump _
  exact sd_paramGap_integrable_and_limit o g mγ Λ m M p' p v masked (some bump) j u
    (sdParamGammas o g u G) α β K (by simp) hm hmγ hΛ hM hp' hp hq

private theorem sd_wardFamily_congr
    (F G : ℝ → (Fin 3 → Fin 4 → ℝ) → ℂ) (V : ℂ)
    (he : ∀ ε : ℝ, 0 < ε → F ε = G ε)
    (hF : (∀ ε : ℝ, 0 < ε → jointEnergyFirstIntegrable 3 (F ε)) ∧
      Tendsto (fun ε : ℝ => jointEnergyFirstIntegral 3 (F ε)) (𝓝[>] 0) (𝓝 V)) :
    (∀ ε : ℝ, 0 < ε → jointEnergyFirstIntegrable 3 (G ε)) ∧
    Tendsto (fun ε : ℝ => jointEnergyFirstIntegral 3 (G ε)) (𝓝[>] 0) (𝓝 V) := by
  constructor
  · exact fun ε hε => he ε hε ▸ hF.1 ε hε
  · refine hF.2.congr' ?_
    have hPos : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioi 0 := self_mem_nhdsWithin
    exact hPos.mono fun ε hε => congrArg (jointEnergyFirstIntegral 3) (he ε hε)

/-- The derivative-form limit for a single loop mass. -/
theorem sd_flavourDerivative_limit (P : Params) (m M : ℝ) (p' p v : Fin 4 → ℝ)
    (α β : Fin 4) (G : SetDSpinMatrix)
    (hm : 0 < m) (hmγ : 0 < P.mγ) (hΛ : P.mγ ≤ P.Λ) (hM : 0 < M)
    (hp' : Minkowski.dot p' p' = -m ^ 2) (hp : Minkowski.dot p p = -m ^ 2)
    (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p)) :
    (∀ ε : ℝ, 0 < ε → jointEnergyFirstIntegrable 3
      (sdFlavourDerivative {P with ε := ε} m M p (p' - p) v α β G)) ∧
    Tendsto (fun ε : ℝ => jointEnergyFirstIntegral 3
      (sdFlavourDerivative {P with ε := ε} m M p (p' - p) v α β G))
      (𝓝[>] 0) (𝓝 (sdParamFlavourDerivative P.mγ P.Λ m M p (p' - p) v α β G)) := by
  let F (ε : ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) :=
    ∑ u₁, ∑ u₀, ∑ u₂, ∑ o : Bool, ∑ g : Fin 3,
      sdParamDerivGapKernel o g P.mγ P.Λ m M ε p (p' - p) v false ℓ ![u₀, u₁, u₂] G α β 1
  unfold sdParamFlavourDerivative
  refine sd_wardFamily_congr F _ _ ?_ ?_
  · intro ε hε
    funext ℓ
    simp only [F, sdFlavourDerivative]
    refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₀ _ =>
      Finset.sum_congr rfl fun u₂ _ => ?_
    simpa only [one_mul] using (sd_exterior_wardBoxesDeriv_eq_param
      {P with ε := ε} hε m M p (p' - p) v ℓ ![u₀, u₁, u₂] G α β 1).symm
  · apply sd_paramFiniteSum_integrable_limit
    intro u₁ _
    apply sd_paramFiniteSum_integrable_limit
    intro u₀ _
    apply sd_paramFiniteSum_integrable_limit
    intro u₂ _
    apply sd_paramFiniteSum_integrable_limit
    intro o _
    apply sd_paramFiniteSum_integrable_limit
    intro g _
    exact sd_paramDerivGap_integrable_limit o g P.mγ P.Λ m M p' p v false ![u₀, u₁, u₂] G α β
      1 hm hmγ hΛ hM hp' hp hq

/-- The remainder before multiplication by the prescription regulator has a finite limit. -/
theorem sd_flavourRemainder_limit (P : Params) (m M : ℝ) (p' p v : Fin 4 → ℝ)
    (α β : Fin 4)
    (hm : 0 < m) (hmγ : 0 < P.mγ) (hΛ : P.mγ ≤ P.Λ) (hM : 0 < M)
    (hp' : Minkowski.dot p' p' = -m ^ 2) (hp : Minkowski.dot p p = -m ^ 2)
    (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p)) :
    (∀ ε : ℝ, 0 < ε → jointEnergyFirstIntegrable 3
      (sdFlavourRemainder {P with ε := ε} m M p (p' - p) v α β)) ∧
    Tendsto (fun ε : ℝ => jointEnergyFirstIntegral 3
      (sdFlavourRemainder {P with ε := ε} m M p (p' - p) v α β))
      (𝓝[>] 0) (𝓝 (sdParamFlavourRemainder P.mγ P.Λ m M p (p' - p) v α β)) := by
  let F (ε : ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) :=
    ∑ u₁, ∑ u₀, ∑ u₂, ∑ o : Bool, ∑ g : Fin 3,
      (sdParamDerivGapKernel o g P.mγ P.Λ m M ε p (p' - p) v true ℓ ![u₀, u₁, u₂]
          (Dirac.slash (p' - p)) α β 1 +
        sdParamGapKernel o g P.mγ P.Λ m M ε p (p' - p) v true none 0 ℓ ![u₀, u₁, u₂]
          (sdParamGammas o g ![u₀, u₁, u₂] (Dirac.slash v)) α β 1)
  unfold sdParamFlavourRemainder
  refine sd_wardFamily_congr F _ _ ?_ ?_
  · intro ε hε
    funext ℓ
    simp only [F, sdFlavourRemainder]
    refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₀ _ =>
      Finset.sum_congr rfl fun u₂ _ => ?_
    simpa only [one_mul] using (sd_exterior_wardRemainderDeriv_eq_param
      {P with ε := ε} hε m M p (p' - p) v ℓ ![u₀, u₁, u₂] α β 1).symm
  · apply sd_paramFiniteSum_integrable_limit
    intro u₁ _
    apply sd_paramFiniteSum_integrable_limit
    intro u₀ _
    apply sd_paramFiniteSum_integrable_limit
    intro u₂ _
    apply sd_paramFiniteSum_integrable_limit
    intro o _
    apply sd_paramFiniteSum_integrable_limit
    intro g _
    apply sd_paramAdd_integrable_limit
    · exact sd_paramDerivGap_integrable_limit o g P.mγ P.Λ m M p' p v true ![u₀, u₁, u₂]
        (Dirac.slash (p' - p)) α β 1 hm hmγ hΛ hM hp' hp hq
    · exact sd_paramGap_integrable_and_limit o g P.mγ P.Λ m M p' p v true none 0 ![u₀, u₁, u₂]
        (sdParamGammas o g ![u₀, u₁, u₂] (Dirac.slash v)) α β 1 (fun _ => rfl)
        hm hmγ hΛ hM hp' hp hq

end QED.ChainProof.SetDWard

end
