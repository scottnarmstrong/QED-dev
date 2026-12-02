/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPauliValue
public import QED.ChainProof.RegLink
import QED.ChainProof.SetDFixedLinkReality
import QED.ChainProof.SetDCov
import QED.ChainProof.SetDWardSoftContinuity

/-! # The fixed-regulator model link for set (d)

The derivative form of the vertex supplies the canonical Pauli limit.
Cyclic spatial covariance identifies it with the averaged rest projection,
and the two flavour conditions identify the Pauli–Villars combination.
-/

public section

open Complex Filter Matrix
open scoped Topology
open QED.WickModel (Params IsOnePI)
open QED.ChainProof.RegLink QED.ChainProof.SetAPauli QED.ChainProof.SetDWard
open QED.TwoLoop.PauliZero

namespace QED.ChainProof.SetDPauli

private theorem covariantPauliValue_add (e m : ℝ)
    (X Y : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    covariantPauliValue e m (X + Y) = covariantPauliValue e m X + covariantPauliValue e m Y := by
  simp only [covariantPauliValue_eq_transverse, Pi.add_apply, Finset.sum_add_distrib,
    Matrix.add_mul, trace_add, mul_add, add_div]
  ac_rfl

private theorem covariantPauliValue_smul (e m : ℝ) (c : ℂ)
    (X : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    covariantPauliValue e m (c • X) = c * covariantPauliValue e m X := by
  simp only [covariantPauliValue_eq_transverse, Pi.smul_apply, Matrix.smul_mul, trace_smul,
    smul_eq_mul, ← Finset.mul_sum, mul_left_comm (m : ℂ) c, mul_div_assoc]

private theorem normalized_sdPauliFlavour (e m mγ Λ M : ℝ) (he : e ≠ 0) :
    covariantPauliValue e m (sdSoftTensor e m mγ Λ M (restMomentum m) (restMomentum m)) =
      (e : ℂ) ^ 6 / (64 * (Real.pi : ℂ) ^ 6) * (sdPauliFlavour e m mγ Λ M : ℂ) := by
  let z := covariantPauliValue e m (sdSoftTensor e m mγ Λ M (restMomentum m) (restMomentum m))
  have hz : (z.re : ℂ) = z := by
    apply Complex.ext
    · exact ofReal_re _
    · rw [ofReal_im, im_covariantPauliValue_sdSoftTensor_rest e m mγ Λ M]
  change z = _
  unfold sdPauliFlavour
  push_cast
  change z = _ * (_ * (z.re : ℂ))
  rw [hz]
  have heC : (e : ℂ) ≠ 0 := ofReal_ne_zero.mpr he
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

private theorem covariantPauliValue_sdSoftTensor_sum (P₀ : Params)
    (M₁ M₂ c₁ c₂ mγ Λ : ℝ) (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    (hM₁ : P₀.m < M₁) (hM₂ : P₀.m < M₂) (hPV₁ : 1 + c₁ + c₂ = 0)
    (hPV₂ : P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0) :
    let T (M : ℝ) := sdSoftTensor P₀.e P₀.m mγ Λ M (restMomentum P₀.m) (restMomentum P₀.m)
    covariantPauliValue P₀.e P₀.m (T P₀.m + (c₁ : ℂ) • T M₁ + (c₂ : ℂ) • T M₂) =
      (P₀.e : ℂ) ^ 6 * (sdPauliValue P₀.e P₀.m mγ Λ M₁ M₂ : ℂ) / (64 * (Real.pi : ℂ) ^ 6) := by
  dsimp only
  simp only [covariantPauliValue_add, covariantPauliValue_smul,
    normalized_sdPauliFlavour _ _ _ _ _ he]
  have h := RegDecouple.flavourSum_eq_pvValue hm hM₁ hM₂ hPV₁ hPV₂
    (sdPauliFlavour P₀.e P₀.m) mγ Λ
  have hC := congrArg (fun x : ℝ => (x : ℂ)) h
  push_cast at hC
  change _ = (P₀.e : ℂ) ^ 6 * (RegDecouple.pvValue P₀.m (sdPauliFlavour P₀.e P₀.m) mγ Λ M₁ M₂ :
    ℂ) / (64 * (Real.pi : ℂ) ^ 6)
  rw [← hC]
  ring

/-- The order-seven set (d) model has the declared Pauli value at fixed regulators. -/
theorem fixedLink_setD (P₀ : Params) (he : P₀.e ≠ 0) (hm : 0 < P₀.m) :
    FixedLink (fun C _ => IsOnePI C ∧ ThreeLoop.IsSetD C) P₀ (sdPauliValue P₀.e P₀.m) := by
  refine fixedLink_setD_of_tendsto P₀ he (sdPauliValue P₀.e P₀.m) ?_
  intro M₁ M₂ c₁ c₂ mγ Λ hM₁ hM₂ hPV₁ hPV₂ hmγ hΛ hmΛ h2m D hD
  have hAdm : SetAAdm P₀ M₁ M₂ c₁ c₂ mγ Λ D :=
    ⟨hM₁, hM₂, hPV₁, hPV₂, hmγ, hΛ, hmΛ, h2m, hD⟩
  let Lim := setDVertexLimit (RegLink.regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
    (RegLink.regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D
  have H : CovFamily P₀.m Lim := SetDCov.covFamily_setDVertexLimit P₀ M₁ M₂ c₁ c₂ mγ Λ D hAdm
  refine ⟨H, ?_⟩
  let T (M Q : ℝ) := sdSoftTensor P₀.e P₀.m mγ Λ M (boostMomentum P₀.m Q) (restMomentum P₀.m)
  let W (Q : ℝ) := T P₀.m Q + (c₁ : ℂ) • T M₁ Q + (c₂ : ℂ) • T M₂ Q
  have hT (M : ℝ) (hM : 0 < M) : ContinuousAt (T M) 0 :=
    continuousAt_sdSoftTensor_canonical P₀.e P₀.m mγ Λ M hm hmγ hmΛ.le hM
  have hW : ContinuousAt W 0 :=
    ((hT P₀.m hm).add ((hT M₁ (hm.trans hM₁)).const_smul (c₁ : ℂ))).add
      ((hT M₂ (hm.trans hM₂)).const_smul (c₂ : ℂ))
  have hDeriv : ∀ᶠ Q in 𝓝[>] (0 : ℝ), ∀ V, Lim (boostMomentum P₀.m Q) (restMomentum P₀.m) V →
      ∀ ρ, V ρ = ∑ μ,
        (-(Minkowski.lower (boostMomentum P₀.m Q - restMomentum P₀.m) μ : ℂ)) • W Q μ ρ := by
    filter_upwards [self_mem_nhdsWithin] with Q hQ
    intro V hV ρ
    exact setDVertexLimit_eq_derivative P₀ M₁ M₂ c₁ c₂ mγ Λ D hAdm
      _ _ (H.isPairQ_canonical hQ) hV ρ
  have ht := tendsto_pauliAtCanonical_of_derivative he H hW hDeriv
  have hzero : boostMomentum P₀.m 0 = restMomentum P₀.m := by
    simp [boostMomentum, restMomentum]
  have hrot : rotTensor cycC spinC spinCInv (W 0) = W 0 := by
    simpa only [W, T, hzero] using
      SetDCov.rotTensor_cycC_sdSoftTensor_flavourSum_rest P₀.e P₀.m mγ Λ M₁ M₂ c₁ c₂
        hm hmγ hmΛ.le (hm.trans hM₁) (hm.trans hM₂)
  rw [derivativePauliValue_eq_covariant_of_rot isSpinLift_cycC hrot] at ht
  have hval : covariantPauliValue P₀.e P₀.m (W 0) =
      (P₀.e : ℂ) ^ 6 * (sdPauliValue P₀.e P₀.m mγ Λ M₁ M₂ : ℂ) / (64 * (Real.pi : ℂ) ^ 6) := by
    simpa only [W, T, hzero] using
      covariantPauliValue_sdSoftTensor_sum P₀ M₁ M₂ c₁ c₂ mγ Λ he hm hM₁ hM₂ hPV₁ hPV₂
  rw [hval] at ht
  exact ht

end QED.ChainProof.SetDPauli
