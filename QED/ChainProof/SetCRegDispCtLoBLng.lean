/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegDispCtLoBDec
import QED.ChainProof.SetCRegDispCtLoBCO
import QED.TwoLoop.VPHalfAtAssemblyLimit

/-!
# The longitudinal remainder at vanishing regulator

When the momentum on the inserted line is at rest, its longitudinal numerator is odd in
the spatial loop momentum. The Ward identity separates an odd integrand from terms with
an explicit regulator factor and bounded energy-first integrals.
-/

public section

open Complex Filter Topology
open QED.WickModel (Params)
open QED.OneLoop (denom energyFirstIntegral)

namespace QED.ChainProof.CtLoB

open QED.Dirac QED.TwoLoop.PauliZero QED.TwoLoop.VPUnitNested
open QED.TwoLoop.PauliZeroLimit (pauliNum)
open QED.TwoLoop.Bridge (propDenom propDenom_ne_zero)
open QED.TwoLoop.Insertion (photonScalar)
open QED.TwoLoop.VPHalfAt (vpLoopEps)
open QED.TwoLoop.VPHalfAtLimit (prodIntegrand propDenom_eq_denom)
open QED.TwoLoop.VPHalfAtAssembly (tendsto_mul_of_le_eps)

private noncomputable def cbOdd (Q : Params) (N : (Fin 4 → ℝ) → ℂ) (ε : ℝ)
    (k : Fin 4 → ℝ) : ℂ :=
  let D := (propDenom Q.m ε (restMomentum Q.m + k))⁻¹
  vpLoopEps Q ε (Minkowski.dot k k) * photonScalar Q.mγ Q.Λ ε k ^ 2 *
    (D + (ε : ℂ) * I * (D * D)) * N k

private theorem cbOdd_neg (Q : Params) {N : (Fin 4 → ℝ) → ℂ}
    (hN : ∀ (t : ℝ) (v : Fin 3 → ℝ), N (Fin.cons t (-v)) = -N (Fin.cons t v))
    (ε t : ℝ) (v : Fin 3 → ℝ) :
    cbOdd Q N ε (Fin.cons t (-v)) = -cbOdd Q N ε (Fin.cons t v) := by
  have hdot : Minkowski.dot (Fin.cons t (-v)) (Fin.cons t (-v)) =
      Minkowski.dot (Fin.cons t v) (Fin.cons t v) := by
    simp [Minkowski.dot_eq, cons_eq_vec]
  simp only [cbOdd, hdot, photonScalar, propDenom_rest_neg, hN, mul_neg]

private theorem cbLng_cancel (Q : Params) {ε : ℝ} (hε : 0 < ε) (k : Fin 4 → ℝ) :
    ((Minkowski.dot k k + Q.m ^ 2 : ℝ) : ℂ) * (propDenom Q.m ε k)⁻¹ =
      1 + (ε : ℂ) * I * (propDenom Q.m ε k)⁻¹ := by
  have hD : ((Minkowski.dot k k + Q.m ^ 2 : ℝ) : ℂ) = propDenom Q.m ε k + (ε : ℂ) * I := by
    simp [propDenom]
  rw [hD, add_mul, mul_inv_cancel₀ (propDenom_ne_zero hε.ne' k)]

private theorem tendsto_efi_cbLng_of_affine (Q : Params)
    (hm : 0 < Q.m) (hmγ : 0 < Q.mγ) (hΛ : 0 < Q.Λ) (hM₁ : Q.m ≤ Q.M₁) (hM₂ : Q.m ≤ Q.M₂)
    {p' p : Fin 4 → ℝ} (hp' : Minkowski.dot p' p' = -Q.m ^ 2)
    (hp : Minkowski.dot p p = -Q.m ^ 2) (hp0' : 0 < p' 0) (hp0 : 0 < p 0) (d : Fin 2)
    (c : Fin 4 → ℂ) {F : ℝ → (Fin 4 → ℝ) → ℂ}
    (hOdd : ∀ (t : ℝ) (v : Fin 3 → ℝ), affN 0 c (Fin.cons t (-v)) = -affN 0 c (Fin.cons t v))
    (hF : ∀ᶠ ε in 𝓝[>] (0 : ℝ), EFInt (F ε))
    (hSplit : ∀ {ε : ℝ}, 0 < ε → ∀ k, F ε k = cbOdd Q (affN 0 c) ε k +
      (((Q.Λ ^ 2 - Q.mγ ^ 2) ^ 2 : ℝ) : ℂ) * ((ε : ℂ) * I) *
        (undV (affN 0 c) Q.m (phMs Q) p' p ε k * vpLoopEps Q ε (Minkowski.dot k k) +
          ((ε : ℂ) * I) *
            (dblV (affN 0 c) Q.m (phMs Q) d p' p ε k * vpLoopEps Q ε (Minkowski.dot k k)))) :
    Tendsto (fun ε => energyFirstIntegral (F ε)) (𝓝[>] 0) (𝓝 0) := by
  let M₀ := min (min Q.mγ Q.Λ) Q.m
  have hM₀ : 0 < M₀ := lt_min (lt_min hmγ hΛ) hm
  have hMs : ∀ i, M₀ ≤ phMs Q i :=
    fun i => (min_le_left (min Q.mγ Q.Λ) Q.m).trans (le_phMs Q i)
  have hlo : M₀ ≤ Q.m := min_le_right _ _
  have hf : ∀ f, Q.m ≤ Q.mass f := by
    intro f
    fin_cases f
    · exact le_rfl
    · exact hM₁
    · exact hM₂
  have hmass : ∀ f, Q.mass f ≠ 0 := fun f => (hm.trans_le (hf f)).ne'
  obtain ⟨_, _, hU⟩ := asmGood_undV hm hM₀ hp' hp hp0' hp0 (continuous_affN 0 c)
    (affN_cons 0 c) (norm_affN_le 0 c) (by decide) (phMs Q) hMs Q hlo hf
  obtain ⟨_, _, hD⟩ := asmGood_dblV hm hM₀ hp' hp hp0' hp0 (continuous_affN 0 c)
    (affN_cons 0 c) (norm_affN_le 0 c) d (by decide) (phMs Q) hMs Q hlo hf
  let U := fun ε k => undV (affN 0 c) Q.m (phMs Q) p' p ε k * vpLoopEps Q ε (Minkowski.dot k k)
  let D := fun ε k => dblV (affN 0 c) Q.m (phMs Q) d p' p ε k * vpLoopEps Q ε (Minkowski.dot k k)
  obtain ⟨KU, hKU⟩ : ∃ K : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      EFInt (U ε) ∧ ‖energyFirstIntegral (U ε)‖ ≤ K :=
    exists_bound_asmL Q hmass (measurable_undV (continuous_affN 0 c) _ _ _ _) hU
  obtain ⟨KD, hKD⟩ : ∃ K : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      EFInt (D ε) ∧ ‖energyFirstIntegral (D ε)‖ ≤ K :=
    exists_bound_asmL Q hmass (measurable_dblV (continuous_affN 0 c) _ _ _ _ _) hD
  let a : ℝ → ℂ := fun ε => (ε : ℂ) * I
  let B : ℂ := (((Q.Λ ^ 2 - Q.mγ ^ 2) ^ 2 : ℝ) : ℂ)
  have ha : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖a ε‖ ≤ 1 * ε := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp [a, abs_of_pos hε]
  have ha0 : Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous a := by
      dsimp only [a]
      fun_prop
    simpa [a] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have tU := tendsto_mul_of_le_eps ha (hKU.mono fun _ h => h.2)
  have tD := tendsto_mul_of_le_eps ha (hKD.mono fun _ h => h.2)
  have hlim : Tendsto (fun ε => B *
      (a ε * energyFirstIntegral (U ε) + a ε * (a ε * energyFirstIntegral (D ε))))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul, add_zero, mul_zero] using (tU.add (ha0.mul tD)).const_mul B
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hF, hKU, hKD] with ε (hε : 0 < ε) hFε hUε hDε
  let R := fun k => (B * a ε) * (U ε k + a ε * D ε k)
  have hR : EFInt R := (hUε.1.add (hDε.1.const_mul (a ε))).const_mul (B * a ε)
  have hRO : (fun k => F ε k + (-1) * R k) = cbOdd Q (affN 0 c) ε := by
    funext k
    rw [hSplit hε k]
    change cbOdd Q (affN 0 c) ε k + R k + (-1) * R k = _
    ring
  have hO : EFInt (cbOdd Q (affN 0 c) ε) :=
    hRO ▸ hFε.add (hR.const_mul (-1))
  have hE : F ε = fun k => cbOdd Q (affN 0 c) ε k + R k := funext (hSplit hε)
  rw [hE, efi_add hO hR, efi_eq_zero_of_odd (cbOdd_neg Q hOdd ε), zero_add]
  simp only [R, efi_const_mul, efi_add hUε.1 (hDε.1.const_mul (a ε))]
  ring

/-- The incoming longitudinal remainder vanishes as the regulator tends to zero. -/
theorem tendsto_efi_cbLng0 (Q : Params) (hm : 0 < Q.m) (hmγ : 0 < Q.mγ) (hΛ : 0 < Q.Λ)
    (hM₁ : Q.m ≤ Q.M₁) (hM₂ : Q.m ≤ Q.M₂) {p' : Fin 4 → ℝ}
    (hp' : Minkowski.dot p' p' = -Q.m ^ 2) (hp0' : 0 < p' 0)
    (hq : 0 < Minkowski.dot (p' - restMomentum Q.m) (p' - restMomentum Q.m))
    (hL : ∀ᶠ ε in 𝓝[>] (0 : ℝ), EFInt (cbLng0 Q p' (restMomentum Q.m) ε)) :
    Tendsto (fun ε => QED.OneLoop.energyFirstIntegral (cbLng0 Q p' (restMomentum Q.m) ε))
      (𝓝[>] 0) (𝓝 0) := by
  let c : Fin 4 → ℂ := fun ν => ((Minkowski.metric ν ν : ℝ) : ℂ) * ggWt Q.m p' (restMomentum Q.m) ν
  have hN : affN 0 c = spatL Q.m p' := by
    funext k
    simp only [affN, c, zero_add, spatL, Minkowski.lower_eq]
    refine Finset.sum_congr rfl fun ν _ => ?_
    fin_cases ν <;> simp [Minkowski.metric]
  refine tendsto_efi_cbLng_of_affine Q hm hmγ hΛ hM₁ hM₂
    hp' (dot_restMomentum (m := Q.m)) hp0' (restMomentum_pos hm) 0 c ?_ hL ?_
  · simpa only [hN] using spatL_neg hm.ne' hp' hq
  · intro ε hε k
    have hMom : dblMom 0 p' (restMomentum Q.m) k = restMomentum Q.m + k := rfl
    have hpauli : pauliNum Q.m p' (restMomentum Q.m) (fun μ => gamma μ * slash k) =
        affN 0 c k := by
      rw [hN]
      exact pauliNum_gamma_slash _ _ _ _
    rw [cbLng0, hpauli, mul_assoc (vpLoopEps Q ε (Minkowski.dot k k) *
      photonScalar Q.mγ Q.Λ ε k ^ 2) _ (propDenom Q.m ε (p' + k))⁻¹,
      cbLng_cancel Q hε]
    simp only [cbOdd, undV, dblV, prodIntegrand, dblProdIntegrand, hMom,
      cbPhotonScalar_sq Q hε, propDenom_eq_denom, _root_.mul_inv_rev]
    ring

/-- The outgoing longitudinal remainder vanishes as the regulator tends to zero. -/
theorem tendsto_efi_cbLng1 (Q : Params) (hm : 0 < Q.m) (hmγ : 0 < Q.mγ) (hΛ : 0 < Q.Λ)
    (hM₁ : Q.m ≤ Q.M₁) (hM₂ : Q.m ≤ Q.M₂) {p : Fin 4 → ℝ}
    (hp : Minkowski.dot p p = -Q.m ^ 2) (hp0 : 0 < p 0)
    (hq : 0 < Minkowski.dot (restMomentum Q.m - p) (restMomentum Q.m - p))
    (hL : ∀ᶠ ε in 𝓝[>] (0 : ℝ), EFInt (cbLng1 Q (restMomentum Q.m) p ε)) :
    Tendsto (fun ε => QED.OneLoop.energyFirstIntegral (cbLng1 Q (restMomentum Q.m) p ε))
      (𝓝[>] 0) (𝓝 0) := by
  let c : Fin 4 → ℂ := fun ν => ((Minkowski.metric ν ν : ℝ) : ℂ) * ggWtO Q.m (restMomentum Q.m) p ν
  have hN : affN 0 c = spatLO Q.m p := by
    funext k
    simp only [affN, c, zero_add, spatLO, Minkowski.lower_eq]
    refine Finset.sum_congr rfl fun ν _ => ?_
    fin_cases ν <;> simp [Minkowski.metric]
  refine tendsto_efi_cbLng_of_affine Q hm hmγ hΛ hM₁ hM₂
    (dot_restMomentum (m := Q.m)) hp (restMomentum_pos hm) hp0 1 c ?_ hL ?_
  · simpa only [hN] using spatLO_neg hm.ne' hp hq
  · intro ε hε k
    have hMom : dblMom 1 (restMomentum Q.m) p k = restMomentum Q.m + k := rfl
    have hpauli : pauliNum Q.m (restMomentum Q.m) p (fun μ => slash k * gamma μ) =
        affN 0 c k := by
      rw [hN]
      exact pauliNum_slash_gamma _ _ _ _
    rw [cbLng1, hpauli, mul_assoc (vpLoopEps Q ε (Minkowski.dot k k) *
      photonScalar Q.mγ Q.Λ ε k ^ 2) _ (propDenom Q.m ε (p + k))⁻¹,
      cbLng_cancel Q hε]
    simp only [cbOdd, undV, dblV, prodIntegrand, dblProdIntegrand, hMom,
      cbPhotonScalar_sq Q hε, propDenom_eq_denom, _root_.mul_inv_rev]
    ring

end QED.ChainProof.CtLoB
