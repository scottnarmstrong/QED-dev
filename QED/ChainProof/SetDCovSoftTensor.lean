/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardSoftTensor
public import QED.ChainProof.SetDCovWordValue

/-! # Lorentz covariance of the per-flavour soft tensor -/

public section

open Complex Matrix
open QED.ChainProof.SetDWard QED.ChainProof.SetDNest
open QED.TwoLoop.LimitCovariance
open QED.Dirac (gamma)

namespace QED.ChainProof.SetDCov

variable {L : Matrix (Fin 4) (Fin 4) ℝ} {S T : SetDSpinMatrix}

private def photonLabels : (Fin 4 × Fin 4 × Fin 4) ≃ (Fin 3 → Fin 4) where
  toFun t := ![t.2.1, t.1, t.2.2]
  invFun u := (u 1, u 0, u 2)
  left_inv t := by rcases t with ⟨i, j, k⟩; rfl
  right_inv u := by funext i; fin_cases i <;> rfl

private theorem sum_photonLabels (F : (Fin 3 → Fin 4) → ℂ) :
    (∑ u₁, ∑ u₀, ∑ u₂, F ![u₀, u₁, u₂]) = ∑ u, F u := by
  simpa only [Fintype.sum_prod_type, photonLabels, Equiv.coe_fn_mk] using photonLabels.sum_comp F

private theorem sdSoftTensor_words (e m mγ Λ M : ℝ) (p' p : Fin 4 → ℝ) (μ ρ : Fin 4) :
    sdSoftTensor e m mγ Λ M p' p μ ρ =
      sdSoftVertexNorm e • ∑ o : Bool, ∑ g : Fin 3,
        ∑ j ∈ Finset.univ.filter (fun j => (sdSlots g j).2), ∑ bump : Bool, ∑ s : Fin 3 → Bool,
          sdCovWordValue o g (sdParamPhotonMass mγ Λ s) m M p (p' - p) bump j s μ ρ := by
  ext α β
  simp only [sdSoftTensor, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  congr 1
  unfold sdParamFlavourDerivative
  rw [sum_photonLabels (fun u => ∑ o : Bool, ∑ g : Fin 3,
    sdParamDerivGapValue o g mγ Λ m M p (p' - p) (sdRaisedDirection ρ) false u (gamma μ) α β 1)]
  simp only [sdParamDerivGapValue, sdParamGapValue, sdCovWordValue, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun bump _ => ?_
  rw [Finset.sum_comm]
  simp only [one_mul]

private noncomputable def sdVec2Act (L : Matrix (Fin 4) (Fin 4) ℝ)
    (W : Fin 4 → Fin 4 → SetDSpinMatrix) (μ ρ : Fin 4) : SetDSpinMatrix :=
  ∑ a, ∑ b, ((L μ a : ℂ) * (L ρ b : ℂ)) • W a b

private theorem sdVec2Act_sum {ι : Type*} (s : Finset ι) (W : ι → Fin 4 → Fin 4 → SetDSpinMatrix)
    (μ ρ : Fin 4) :
    sdVec2Act L (fun a b => ∑ i ∈ s, W i a b) μ ρ = ∑ i ∈ s, sdVec2Act L (W i) μ ρ := by
  simp only [sdVec2Act, Finset.smul_sum]
  calc
    _ = ∑ a, ∑ i ∈ s, ∑ b, ((L μ a : ℂ) * (L ρ b : ℂ)) • W i a b :=
      Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem sdVec2Act_smul (c : ℂ) (W : Fin 4 → Fin 4 → SetDSpinMatrix) (μ ρ : Fin 4) :
    sdVec2Act L (fun a b => c • W a b) μ ρ = c • sdVec2Act L W μ ρ := by
  simp only [sdVec2Act, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => smul_comm _ _ _

/-- At the on-shell momenta of the model link, the per-flavour soft tensor transforms in
both vector indices. The nonnegative transfer range includes the coincident rest pair. -/
theorem sdSoftTensor_cov (e m mγ Λ M : ℝ)
    (L : Matrix (Fin 4) (Fin 4) ℝ) (S T : SetDSpinMatrix) (hS : IsSpinLift L S T)
    (p' p : Fin 4 → ℝ)
    (hm : 0 < m) (hmγ : 0 < mγ) (hΛ : mγ ≤ Λ) (hM : 0 < M)
    (hp' : Minkowski.dot p' p' = -m ^ 2) (hp : Minkowski.dot p p = -m ^ 2)
    (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p)) (μ ρ : Fin 4) :
    S * sdSoftTensor e m mγ Λ M (L *ᵥ p') (L *ᵥ p) μ ρ * T =
      ∑ a, ∑ b, ((L μ a : ℂ) * (L ρ b : ℂ)) • sdSoftTensor e m mγ Λ M p' p a b := by
  let B := min (mγ ^ 2) (M ^ 2)
  have hB : 0 < B := by dsimp [B]; positivity
  have hγ (s : Fin 3 → Bool) (i : Fin 3) : B ≤ sdParamPhotonMass mγ Λ s i ^ 2 := by
    unfold sdParamPhotonMass
    split
    · exact (min_le_left _ _).trans (pow_le_pow_left₀ hmγ.le hΛ _)
    · exact min_le_left _ _
  have hw (o : Bool) (g : Fin 3) (j : Fin 4) (bump : Bool) (s : Fin 3 → Bool) :
      S * sdCovWordValue o g (sdParamPhotonMass mγ Λ s) m M (L *ᵥ p)
        (L *ᵥ (p' - p)) bump j s μ ρ * T =
        sdVec2Act L (sdCovWordValue o g (sdParamPhotonMass mγ Λ s) m M p (p' - p)
          bump j s) μ ρ :=
    sdCovWordValue_map hS o g _ m M B p' p bump j s μ ρ hm hB (hγ s) (min_le_right _ _) hp' hp hq
  change _ = sdVec2Act L (sdSoftTensor e m mγ Λ M p' p) μ ρ
  have hW : sdSoftTensor e m mγ Λ M p' p = fun a b =>
      sdSoftVertexNorm e • ∑ o : Bool, ∑ g : Fin 3,
        ∑ j ∈ Finset.univ.filter (fun j => (sdSlots g j).2), ∑ bump : Bool, ∑ s : Fin 3 → Bool,
          sdCovWordValue o g (sdParamPhotonMass mγ Λ s) m M p (p' - p) bump j s a b := by
    funext a b
    exact sdSoftTensor_words e m mγ Λ M p' p a b
  rw [hW, sdSoftTensor_words]
  simp only [← Matrix.mulVec_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
    Matrix.sum_mul, sdVec2Act_smul, sdVec2Act_sum, hw]

end QED.ChainProof.SetDCov

end
