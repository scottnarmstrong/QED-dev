/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardParamFlavour
public import QED.ChainProof.SetDWardIntegrated
import QED.GradedProof.SE2Decomp

/-! # The per-flavour soft-derivative tensor and the model's flavour sum -/

public section

open Complex Filter Set
open scoped Topology
open QED.WickModel (Params)
open QED.ChainProof.SetDNest
open QED.TwoLoop QED.TwoLoop.ClassLimit
open QED.GradedProof.SE2 (jointEnergyFirstIntegral_sum)

namespace QED.ChainProof.SetDWard

/-- The order-seven family vertex normalization includes the fermion loop sign. -/
@[expose] noncomputable def sdSoftVertexNorm (e : ℝ) : ℂ :=
  (-(1 / I)) * ((((2 * Real.pi) ^ (4 * 3) : ℝ) : ℂ)⁻¹ * ((I * e) ^ 7 * (1 / I) ^ 9))

/-- The per-flavour soft-derivative tensor at fixed photon regulators. Each term is an explicit
regulator-free Feynman value with the product-rule and spin factors of that ordering. -/
@[expose] noncomputable def sdSoftTensor (e m mγ Λ M : ℝ) (p' p : Fin 4 → ℝ) :
    Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  fun μ ρ => Matrix.of fun α β =>
    sdSoftVertexNorm e * sdParamFlavourDerivative mγ Λ m M p (p' - p)
      (sdRaisedDirection ρ) α β (Dirac.gamma μ)

private theorem sd_modelPack_split_flavour (P : Params) {F : Type} [Fintype F]
    (Φ : Lepton.Flavors F) (p q : Fin 4 → ℝ) (ℓ : Fin 3 → Fin 4 → ℝ) (α β : Fin 4)
    (box : ℝ → (Fin 3 → Fin 4) → ℂ) :
    sdModelPack P Φ p q ℓ α β box =
      sdModelNorm P * ∑ f, (Φ.coeff f : ℂ) * ∑ u₁, ∑ u₀, ∑ u₂,
        sdExterior P (Φ.mass Φ.openLine) p q ℓ ![u₀, u₁, u₂] α β *
          box (Φ.mass f) ![u₀, u₁, u₂] := by
  unfold sdModelPack
  congr 1
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u₁ _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u₀ _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun f _ => ?_
  ring

private theorem sd_modelPack_limit (P : Params) {F : Type} [Fintype F]
    (Φ : Lepton.Flavors F) (p q : Fin 4 → ℝ) (α β : Fin 4)
    (box : ℝ → ℝ → (Fin 3 → Fin 4 → ℝ) → (Fin 3 → Fin 4) → ℂ) (V : F → ℂ)
    (Fε : ℝ → F → (Fin 3 → Fin 4 → ℝ) → ℂ)
    (he : ∀ ε f ℓ, Fε ε f ℓ = ∑ u₁, ∑ u₀, ∑ u₂,
      sdExterior {P with ε := ε} (Φ.mass Φ.openLine) p q ℓ ![u₀, u₁, u₂] α β *
        box ε (Φ.mass f) ℓ ![u₀, u₁, u₂])
    (hF : ∀ f, (∀ ε : ℝ, 0 < ε → jointEnergyFirstIntegrable 3 (Fε ε f)) ∧
      Tendsto (fun ε : ℝ => jointEnergyFirstIntegral 3 (Fε ε f)) (𝓝[>] 0) (𝓝 (V f))) :
    Tendsto (fun ε : ℝ => jointEnergyFirstIntegral 3 (fun ℓ =>
      sdModelPack {P with ε := ε} Φ p q ℓ α β (fun M u => box ε M ℓ u))) (𝓝[>] 0)
      (𝓝 (sdModelNorm P * ∑ f, (Φ.coeff f : ℂ) * V f)) := by
  have h := (tendsto_finsetSum Finset.univ fun f _ => (hF f).2.const_mul (Φ.coeff f : ℂ))
  refine (h.const_mul (sdModelNorm P)).congr' ?_
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioi 0 := self_mem_nhdsWithin
  filter_upwards [hpos] with ε hε
  have hp (ℓ : Fin 3 → Fin 4 → ℝ) :
      sdModelPack {P with ε := ε} Φ p q ℓ α β (fun M u => box ε M ℓ u) =
        sdModelNorm P * ∑ f, (Φ.coeff f : ℂ) * Fε ε f ℓ := by
    rw [sd_modelPack_split_flavour]
    simp only [he]
    rfl
  simp only [hp, jointEnergyFirstIntegral_const_mul]
  rw [jointEnergyFirstIntegral_sum Finset.univ (fun f => (Φ.coeff f : ℂ)) (Fε ε)
    fun f _ => (hF f).1 ε hε]

/-- At fixed masses the derivative of the model's regulated sum tends to the corresponding
sum of the flavour contributions. -/
theorem sd_modelDerivative_limit (P : Params) {F : Type} [Fintype F]
    (Φ : Lepton.Flavors F) (p' p v : Fin 4 → ℝ) (α β : Fin 4) (G : SetDSpinMatrix)
    (hm : 0 < Φ.mass Φ.openLine) (hmγ : 0 < P.mγ) (hΛ : P.mγ ≤ P.Λ)
    (hM : ∀ f, 0 < Φ.mass f)
    (hp' : Minkowski.dot p' p' = -(Φ.mass Φ.openLine) ^ 2)
    (hp : Minkowski.dot p p = -(Φ.mass Φ.openLine) ^ 2)
    (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p)) :
    Tendsto (fun ε : ℝ => jointEnergyFirstIntegral 3
      (sdModelDerivative {P with ε := ε} Φ p (p' - p) v α β G)) (𝓝[>] 0)
      (𝓝 (sdModelNorm P * ∑ f, (Φ.coeff f : ℂ) *
        sdParamFlavourDerivative P.mγ P.Λ (Φ.mass Φ.openLine) (Φ.mass f) p (p' - p) v α β G)) := by
  exact sd_modelPack_limit P Φ p (p' - p) α β
    (fun ε M ℓ u => sdWardBoxesDeriv M ε (p' - p) v ℓ u G) _
    (fun ε f => sdFlavourDerivative {P with ε := ε} (Φ.mass Φ.openLine) (Φ.mass f)
      p (p' - p) v α β G) (fun _ _ _ => rfl)
    (fun f => sd_flavourDerivative_limit P _ _ p' p v α β G hm hmγ hΛ (hM f) hp' hp hq)

/-- The regulator factor times the summed Ward remainder tends to zero. -/
theorem sd_modelRemainder_regulator_limit_zero (P : Params) {F : Type} [Fintype F]
    (Φ : Lepton.Flavors F) (p' p v : Fin 4 → ℝ) (α β : Fin 4)
    (hm : 0 < Φ.mass Φ.openLine) (hmγ : 0 < P.mγ) (hΛ : P.mγ ≤ P.Λ)
    (hM : ∀ f, 0 < Φ.mass f)
    (hp' : Minkowski.dot p' p' = -(Φ.mass Φ.openLine) ^ 2)
    (hp : Minkowski.dot p p = -(Φ.mass Φ.openLine) ^ 2)
    (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p)) :
    Tendsto (fun ε : ℝ => ((ε : ℂ) * I) * jointEnergyFirstIntegral 3
      (sdModelRemainder {P with ε := ε} Φ p (p' - p) v α β)) (𝓝[>] 0) (𝓝 0) := by
  have h := sd_modelPack_limit P Φ p (p' - p) α β
    (fun ε M ℓ u => sdWardRemainderDeriv M ε (p' - p) v ℓ u) _
    (fun ε f => sdFlavourRemainder {P with ε := ε} (Φ.mass Φ.openLine) (Φ.mass f)
      p (p' - p) v α β) (fun _ _ _ => rfl)
    (fun f => sd_flavourRemainder_limit P _ _ p' p v α β hm hmγ hΛ (hM f) hp' hp hq)
  have hc : Tendsto (fun ε : ℝ => (ε : ℂ) * I) (𝓝[>] 0) (𝓝 0) := by
    have hc₀ : ContinuousAt (fun ε : ℝ => (ε : ℂ) * I) 0 := by fun_prop
    simpa only [ofReal_zero, zero_mul] using hc₀.tendsto.mono_left nhdsWithin_le_nhds
  change Tendsto (fun ε : ℝ => ((ε : ℂ) * I) * jointEnergyFirstIntegral 3
    (fun ℓ => sdModelRemainder {P with ε := ε} Φ p (p' - p) v α β ℓ)) (𝓝[>] 0) (𝓝 0)
  simpa only [zero_mul, sdModelRemainder] using hc.mul h

end QED.ChainProof.SetDWard

end
