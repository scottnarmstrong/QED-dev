/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardParamGapWord
import QED.GradedProof.SE2Decomp
import QED.GradedProof.X0Sep
import QED.TwoLoop.ClassIntegrableVP

/-! # Regulator limits through finite spin and photon sums -/

public section

open Complex Filter Set
open scoped Topology
open QED.ChainProof.SetDNest QED.TwoLoop QED.TwoLoop.ClassLimit
open QED.GradedProof.X0 (jointEnergyFirstIntegrable_sum')
open QED.GradedProof.SE2 (jointEnergyFirstIntegral_sum)

namespace QED.ChainProof.SetDWard

/-- Finite sums commute with the prescription limit when the summands are genuine integrals. -/
theorem sd_paramFiniteSum_integrable_limit {ι : Type*} (s : Finset ι)
    (F : ℝ → ι → (Fin 3 → Fin 4 → ℝ) → ℂ) (V : ι → ℂ)
    (h : ∀ i ∈ s, (∀ ε : ℝ, 0 < ε → jointEnergyFirstIntegrable 3 (F ε i)) ∧
      Tendsto (fun ε : ℝ => jointEnergyFirstIntegral 3 (F ε i)) (𝓝[>] 0) (𝓝 (V i))) :
    (∀ ε : ℝ, 0 < ε → jointEnergyFirstIntegrable 3 (fun ℓ => ∑ i ∈ s, F ε i ℓ)) ∧
    Tendsto (fun ε : ℝ => jointEnergyFirstIntegral 3 (fun ℓ => ∑ i ∈ s, F ε i ℓ))
      (𝓝[>] 0) (𝓝 (∑ i ∈ s, V i)) := by
  constructor
  · intro ε hε
    exact jointEnergyFirstIntegrable_sum' _ fun i hi => (h i hi).1 ε hε
  · refine (tendsto_finsetSum s fun i hi => (h i hi).2).congr' ?_
    have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioi 0 := self_mem_nhdsWithin
    filter_upwards [hp] with ε hε
    simpa only [one_mul] using (jointEnergyFirstIntegral_sum s (fun _ => 1) (F ε)
      fun i hi => (h i hi).1 ε hε).symm

/-- Two integrable families with limits can be added under the prescription. -/
theorem sd_paramAdd_integrable_limit
    (F G : ℝ → (Fin 3 → Fin 4 → ℝ) → ℂ) (V W : ℂ)
    (hF : (∀ ε : ℝ, 0 < ε → jointEnergyFirstIntegrable 3 (F ε)) ∧
      Tendsto (fun ε : ℝ => jointEnergyFirstIntegral 3 (F ε)) (𝓝[>] 0) (𝓝 V))
    (hG : (∀ ε : ℝ, 0 < ε → jointEnergyFirstIntegrable 3 (G ε)) ∧
      Tendsto (fun ε : ℝ => jointEnergyFirstIntegral 3 (G ε)) (𝓝[>] 0) (𝓝 W)) :
    (∀ ε : ℝ, 0 < ε → jointEnergyFirstIntegrable 3 (fun ℓ => F ε ℓ + G ε ℓ)) ∧
    Tendsto (fun ε : ℝ => jointEnergyFirstIntegral 3 (fun ℓ => F ε ℓ + G ε ℓ))
      (𝓝[>] 0) (𝓝 (V + W)) := by
  constructor
  · intro ε hε
    exact ClassIntegrable.jointEnergyFirstIntegrable_add (hF.1 ε hε) (hG.1 ε hε)
  · refine (hF.2.add hG.2).congr' ?_
    have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioi 0 := self_mem_nhdsWithin
    filter_upwards [hp] with ε hε
    exact (jointEnergyFirstIntegral_add (hF.1 ε hε) (hG.1 ε hε)).symm

/-- The gap value converges after combining all single-mass photon assignments and spin entries. -/
theorem sd_paramGap_integrable_and_limit (o : Bool) (g : Fin 3)
    (mγ Λ m M : ℝ) (p' p v : Fin 4 → ℝ) (masked : Bool)
    (mode : Option Bool) (j : Fin 4) (u : Fin 3 → Fin 4)
    (H : Fin 4 → SetDSpinMatrix) (α β : Fin 4) (K : ℂ)
    (hmask : mode = none → masked = true)
    (hm : 0 < m) (hmγ : 0 < mγ) (hΛ : mγ ≤ Λ) (hM : 0 < M)
    (hp' : Minkowski.dot p' p' = -m ^ 2) (hp : Minkowski.dot p p = -m ^ 2)
    (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p)) :
    (∀ ε : ℝ, 0 < ε → jointEnergyFirstIntegrable 3 (fun ℓ =>
      sdParamGapKernel o g mγ Λ m M ε p (p' - p) v masked mode j ℓ u H α β K)) ∧
    Tendsto (fun ε : ℝ => jointEnergyFirstIntegral 3 (fun ℓ =>
      sdParamGapKernel o g mγ Λ m M ε p (p' - p) v masked mode j ℓ u H α β K))
      (𝓝[>] 0) (𝓝 (sdParamGapValue o g mγ Λ m M p (p' - p) v masked mode j u H α β K)) := by
  unfold sdParamGapKernel sdParamGapValue
  apply sd_paramFiniteSum_integrable_limit
  intro s _
  apply sd_paramFiniteSum_integrable_limit
  intro a _
  apply sd_paramFiniteSum_integrable_limit
  intro b _
  let B := min (mγ ^ 2) (M ^ 2)
  have hB : 0 < B := by dsimp [B]; positivity
  have hγ (i : Fin 3) : B ≤ sdParamPhotonMass mγ Λ s i ^ 2 := by
    unfold sdParamPhotonMass
    split
    · exact (min_le_left _ _).trans (pow_le_pow_left₀ hmγ.le hΛ _)
    · exact min_le_left _ _
  exact sd_paramWord_integrable_and_limit o g (sdParamPhotonMass mγ Λ s) m M B p' p v masked mode j
    (sdParamSpinPairs a b) _ hmask hm hB hγ (min_le_right _ _) hp' hp hq

end QED.ChainProof.SetDWard

end
