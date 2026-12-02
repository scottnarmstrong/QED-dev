/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDCovSoftTensor
public import QED.ChainProof.SetDWardVertexLimit
public import QED.ChainProof.SetDPauliCov

/-! # The set (d) family covariance and the cyclic rest-frame identity -/

public section

open Complex Matrix
open QED.WickModel (Params)
open QED.ChainProof.SetDWard QED.ChainProof.SetDNest
open QED.ChainProof.RegLink
open QED.ChainProof.SetAPauli (RegCt SetAAdm)
open QED.ChainProof.SetDPauli (rotTensor cycC spinC spinCInv isSpinLift_cycC)
open QED.TwoLoop.LimitCovariance QED.TwoLoop.PauliZero
open QED.Dirac (vecAct)

namespace QED.ChainProof.SetDCov

variable {L : Matrix (Fin 4) (Fin 4) ℝ} {S T : SetDSpinMatrix}

private theorem lower_contract_cov (hS : IsSpinLift L S T) (q : Fin 4 → ℝ) (a : Fin 4) :
    ∑ i, (-(Minkowski.lower (L *ᵥ q) i : ℂ)) * (L i a : ℂ) =
      -(Minkowski.lower q a : ℂ) := by
  simp only [neg_mul, Finset.sum_neg_distrib]
  exact congrArg Neg.neg (by exact_mod_cast hS.lower_mulVec_contract q a)

private theorem tensor_contract_map (hS : IsSpinLift L S T) (q : Fin 4 → ℝ)
    (U W : Fin 4 → Fin 4 → SetDSpinMatrix)
    (hW : ∀ μ ρ, S * W μ ρ * T = ∑ a, ∑ b, ((L μ a : ℂ) * (L ρ b : ℂ)) • U a b)
    (ρ : Fin 4) :
    S * (∑ μ, (-(Minkowski.lower (L *ᵥ q) μ : ℂ)) • W μ ρ) * T =
      vecAct L (fun b => ∑ a, (-(Minkowski.lower q a : ℂ)) • U a b) ρ := by
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hW,
    Finset.smul_sum, vecAct]
  rw [sum3_rev]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  simp only [smul_smul, ← Finset.sum_smul]
  congr 1
  rw [← lower_contract_cov hS q a, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem tensor_flavour_map (hS : IsSpinLift L S T) (e m mγ Λ M₁ M₂ c₁ c₂ : ℝ)
    (p' p : Fin 4 → ℝ) (hm : 0 < m) (hmγ : 0 < mγ) (hΛ : mγ ≤ Λ)
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hp' : Minkowski.dot p' p' = -m ^ 2) (hp : Minkowski.dot p p = -m ^ 2)
    (hq : 0 ≤ Minkowski.dot (p' - p) (p' - p)) (μ ρ : Fin 4) :
    let F (u' u : Fin 4 → ℝ) := sdSoftTensor e m mγ Λ m u' u +
      (c₁ : ℂ) • sdSoftTensor e m mγ Λ M₁ u' u + (c₂ : ℂ) • sdSoftTensor e m mγ Λ M₂ u' u
    S * F (L *ᵥ p') (L *ᵥ p) μ ρ * T =
      ∑ a, ∑ b, ((L μ a : ℂ) * (L ρ b : ℂ)) • F p' p a b := by
  dsimp only [Pi.add_apply, Pi.smul_apply]
  have hc (M : ℝ) (hM : 0 < M) :=
    sdSoftTensor_cov e m mγ Λ M L S T hS p' p hm hmγ hΛ hM hp' hp hq μ ρ
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    hc m hm, hc M₁ hM₁, hc M₂ hM₂, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
  have hl (c : ℂ) (M : ℝ) :
      (∑ a, ∑ b, c • (((L μ a : ℂ) * (L ρ b : ℂ)) • sdSoftTensor e m mγ Λ M p' p a b)) =
        ∑ a, ∑ b, ((L μ a : ℂ) * (L ρ b : ℂ)) • (c • sdSoftTensor e m mγ Λ M p' p a b) :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => smul_comm _ _ _
  rw [hl, hl]

private theorem setDVertexLimit_map (P₀ : Params)
    (M₁ M₂ c₁ c₂ mγ Λ : ℝ) (D : RegCt)
    (hAdm : SetAAdm P₀ M₁ M₂ c₁ c₂ mγ Λ D) (hm : 0 < P₀.m)
    (hS : IsSpinLift L S T) (p' p : Fin 4 → ℝ) (hpq : IsPairQ P₀.m p' p)
    (hp₀' : 0 < (L *ᵥ p') 0) (hp₀ : 0 < (L *ᵥ p) 0)
    (V W : Fin 4 → SetDSpinMatrix)
    (hV : SetDPauli.setDVertexLimit (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
      (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D p' p V)
    (hW : SetDPauli.setDVertexLimit (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
      (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D (L *ᵥ p') (L *ᵥ p) W)
    (ρ : Fin 4) : S * W ρ * T = vecAct L V ρ := by
  let F (u' u : Fin 4 → ℝ) := sdSoftTensor P₀.e P₀.m mγ Λ P₀.m u' u +
    (c₁ : ℂ) • sdSoftTensor P₀.e P₀.m mγ Λ M₁ u' u +
    (c₂ : ℂ) • sdSoftTensor P₀.e P₀.m mγ Λ M₂ u' u
  have hqL : L *ᵥ p' - L *ᵥ p = L *ᵥ (p' - p) := (Matrix.mulVec_sub L p' p).symm
  have hpqL : IsPairQ P₀.m (L *ᵥ p') (L *ᵥ p) := by
    refine ⟨(hS.dot_mulVec p' p').trans hpq.1, (hS.dot_mulVec p p).trans hpq.2.1,
      hp₀', hp₀, ?_⟩
    rw [hqL, hS.dot_mulVec]
    exact hpq.2.2.2.2
  have h₁ : V = fun b => ∑ a, (-(Minkowski.lower (p' - p) a : ℂ)) • F p' p a b :=
    funext (setDVertexLimit_eq_derivative P₀ M₁ M₂ c₁ c₂ mγ Λ D hAdm p' p hpq hV)
  have h₂ : W ρ = ∑ a, (-(Minkowski.lower (L *ᵥ (p' - p)) a : ℂ)) • F (L *ᵥ p') (L *ᵥ p) a ρ :=
    (setDVertexLimit_eq_derivative P₀ M₁ M₂ c₁ c₂ mγ Λ D hAdm
      (L *ᵥ p') (L *ᵥ p) hpqL hW ρ).trans (by rw [← hqL])
  have hmγ : 0 < mγ := hAdm.2.2.2.2.1
  have hΛ : mγ ≤ Λ := hAdm.2.2.2.2.2.2.1.le
  rw [h₁, h₂]
  exact tensor_contract_map hS (p' - p) (F p' p) (F (L *ᵥ p') (L *ᵥ p))
    (tensor_flavour_map hS P₀.e P₀.m mγ Λ M₁ M₂ c₁ c₂ p' p hm hmγ hΛ
      (hm.trans hAdm.1) (hm.trans hAdm.2.1) hpq.1 hpq.2.1 hpq.2.2.2.2.le) ρ

/-- At fixed admissible photon and flavour regulators the set (d) limits form a covariant family. -/
theorem covFamily_setDVertexLimit (P₀ : Params)
    (M₁ M₂ c₁ c₂ mγ Λ : ℝ) (D : RegCt)
    (hAdm : SetAAdm P₀ M₁ M₂ c₁ c₂ mγ Λ D) :
    CovFamily P₀.m (SetDPauli.setDVertexLimit (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
      (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D) := by
  have hm : 0 < P₀.m := by linarith [hAdm.2.2.2.2.1, hAdm.2.2.2.2.2.2.2.1]
  exact SetDPauli.covFamily_setDVertexLimit (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
    (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D hm
    (exists_setDVertexLimit P₀ M₁ M₂ c₁ c₂ mγ Λ D hAdm)
    (fun _ _ _ hS => setDVertexLimit_map P₀ M₁ M₂ c₁ c₂ mγ Λ D hAdm hm hS)

private theorem cycC_fixes_rest (m : ℝ) : cycC *ᵥ restMomentum m = restMomentum m := by
  funext i
  fin_cases i <;> simp [cycC, restMomentum, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private theorem rotTensor_eq_of_conj_cov (hS : IsSpinLift L S T)
    (W : Fin 4 → Fin 4 → SetDSpinMatrix)
    (hW : ∀ μ ρ, S * W μ ρ * T =
      ∑ a, ∑ b, ((L μ a : ℂ) * (L ρ b : ℂ)) • W a b) :
    rotTensor L S T W = W := by
  funext μ ρ
  calc
    rotTensor L S T W μ ρ =
      T * (∑ a, ∑ b, ((L μ a : ℂ) * (L ρ b : ℂ)) • W a b) * S := by
        simp only [rotTensor, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = W μ ρ := by
      rw [← hW, ← Matrix.mul_assoc T (S * W μ ρ) T, ← Matrix.mul_assoc T S,
        hS.mul_eq_one', Matrix.one_mul,
        Matrix.mul_assoc, hS.mul_eq_one', Matrix.mul_one]

/-- The explicit cyclic spin lift fixes the per-flavour soft tensor at the rest momentum. -/
theorem rotTensor_cycC_sdSoftTensor_rest (e m mγ Λ M : ℝ)
    (hm : 0 < m) (hmγ : 0 < mγ) (hΛ : mγ ≤ Λ) (hM : 0 < M) :
    rotTensor cycC spinC spinCInv (sdSoftTensor e m mγ Λ M (restMomentum m) (restMomentum m)) =
      sdSoftTensor e m mγ Λ M (restMomentum m) (restMomentum m) := by
  apply rotTensor_eq_of_conj_cov isSpinLift_cycC
  intro μ ρ
  have hq : 0 ≤ Minkowski.dot (restMomentum m - restMomentum m)
      (restMomentum m - restMomentum m) := by simp [Minkowski.dot]
  simpa only [cycC_fixes_rest] using sdSoftTensor_cov e m mγ Λ M cycC spinC spinCInv
    isSpinLift_cycC (restMomentum m) (restMomentum m) hm hmγ hΛ hM
    dot_restMomentum dot_restMomentum hq μ ρ

/-- B3 for the full three-flavour Pauli–Villars sum. -/
theorem rotTensor_cycC_sdSoftTensor_flavourSum_rest (e m mγ Λ M₁ M₂ c₁ c₂ : ℝ)
    (hm : 0 < m) (hmγ : 0 < mγ) (hΛ : mγ ≤ Λ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    let p := restMomentum m
    let W := sdSoftTensor e m mγ Λ m p p + (c₁ : ℂ) • sdSoftTensor e m mγ Λ M₁ p p +
      (c₂ : ℂ) • sdSoftTensor e m mγ Λ M₂ p p
    rotTensor cycC spinC spinCInv W = W := by
  dsimp only
  apply rotTensor_eq_of_conj_cov isSpinLift_cycC
  intro μ ρ
  have hq : 0 ≤ Minkowski.dot (restMomentum m - restMomentum m)
      (restMomentum m - restMomentum m) := by simp [Minkowski.dot]
  simpa only [cycC_fixes_rest] using tensor_flavour_map isSpinLift_cycC e m mγ Λ M₁ M₂ c₁ c₂
    (restMomentum m) (restMomentum m) hm hmγ hΛ hM₁ hM₂ dot_restMomentum dot_restMomentum hq μ ρ

end QED.ChainProof.SetDCov

end
