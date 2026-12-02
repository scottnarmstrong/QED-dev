/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegBndSCMass
public import QED.ChainProof.SetCRegBndShell
import QED.ChainProof.SetCRegBndCoincidence
import QED.ChainProof.SetCKRegLOutR2

/-!
# Group algebra for the real set (c) kernel

The main placements split into ladder, crossed, outer self-energy and corner,
and inner self-energy and corner terms. The shares contribute a shell slope
and value with separate coefficients.
-/

@[expose] public section

open Complex Real Set Filter Topology
open QED.WickModel (Params)
open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitSCLimit
open QED.TwoLoop.UnitSCClose

namespace QED.ChainProof.SetCRegDisp

/-- The normalized real part used by `kerRe`. -/
noncomputable def kerNorm (P₀ : Params) (z : ℂ) : ℝ :=
  64 * π ^ 6 / P₀.e ^ 6 * ((1 / I) * z).re

/-- Ladder placements with the charge counterterm. -/
noncomputable def ladKer (P₀ : Params) (mγ Λ T : ℝ) : ℝ :=
  kerNorm P₀ (uBDT P₀ 0 mγ Λ T + uBDT P₀ 1 mγ Λ T + cbVPKer P₀ mγ Λ T)

/-- Crossed placements. -/
noncomputable def xKer (P₀ : Params) (mγ Λ T : ℝ) : ℝ :=
  kerNorm P₀ (uBDT P₀ 2 mγ Λ T + uBDT P₀ 3 mγ Λ T)

/-- Self-energy and corner placements with a dressed outer photon. -/
noncomputable def scOutKer (P₀ : Params) (mγ Λ T : ℝ) : ℝ :=
  kerNorm P₀
    (uBDT P₀ 4 mγ Λ T + uBDT P₀ 6 mγ Λ T + uBDT P₀ 9 mγ Λ T + uBDT P₀ 10 mγ Λ T)

/-- Self-energy and corner placements with a dressed inner photon. -/
noncomputable def scInKer (P₀ : Params) (mγ Λ T : ℝ) : ℝ :=
  kerNorm P₀
    (uBDT P₀ 5 mγ Λ T + uBDT P₀ 7 mγ Λ T + uBDT P₀ 8 mγ Λ T + uBDT P₀ 11 mγ Λ T)

/-- The Feynman kernel separates into the main terms and the shares. -/
theorem kerRe_feyn_eq_main_add_share (P₀ : Params) (mγ Λ T : ℝ) :
    kerRe P₀ (uBDT P₀) (uCBC P₀) (uSF P₀) mγ Λ T =
      kerRe P₀ (uBDT P₀) (uCBC P₀) (fun _ _ _ _ => 0) mγ Λ T +
      kerRe P₀ (fun _ _ _ _ => 0) (fun _ _ _ _ => 0) (uSF P₀) mγ Λ T := by
  simp only [kerRe, Finset.sum_const_zero, add_zero, zero_add, mul_add, Complex.add_re]

private theorem kerNorm_add (P : Params) (z w : ℂ) :
    kerNorm P (z + w) = kerNorm P z + kerNorm P w := by
  simp only [kerNorm, mul_add, Complex.add_re]

private theorem kerNorm_I_real (P : Params) (r : ℝ) :
    kerNorm P (I * (r : ℂ)) = 64 * π ^ 6 / P.e ^ 6 * r := by
  rw [kerNorm, ← mul_assoc, div_mul_cancel₀ _ I_ne_zero, one_mul, ofReal_re]

/-- Group the main terms by placement, leaving only the mass counterterm separate. -/
theorem kerRe_main_eq_groups (P₀ : Params) (he : P₀.e ≠ 0) (hm : 0 < P₀.m) {mγ Λ T : ℝ}
    (hmγ : 0 < mγ) (hΛ : 0 < Λ) :
    kerRe P₀ (uBDT P₀) (uCBC P₀) (fun _ _ _ _ => 0) mγ Λ T =
      ladKer P₀ mγ Λ T + xKer P₀ mγ Λ T + scOutKer P₀ mγ Λ T + scInKer P₀ mγ Λ T -
        scMassCt (mγ / P₀.m) (Λ / P₀.m) * vpInsertW T ((mγ / P₀.m) ^ 2) ((Λ / P₀.m) ^ 2) := by
  let W := vpInsertW T ((mγ / P₀.m) ^ 2) ((Λ / P₀.m) ^ 2)
  let c := cb01B P₀ mγ Λ
  let u := fun i => uBDT P₀ i mγ Λ T
  have hc : kerNorm P₀ (I * ((-(2 * (P₀.e ^ 4 / (16 * π ^ 4) * c * W))) : ℝ)) =
      -(scMassCt (mγ / P₀.m) (Λ / P₀.m) * W) := by
    rw [kerNorm_I_real, ← normalized_cb01B_eq_scMassCt he hm hmγ hΛ]
    change _ = -(8 * π ^ 2 / P₀.e ^ 2 * c * W)
    field_simp [he, Real.pi_ne_zero]
    ring
  change kerNorm P₀ ((∑ i, u i) + (∑ k, uCBC P₀ k mγ Λ T) + ∑ _ : Fin 5, (0 : ℂ)) = _
  rw [Finset.sum_const_zero, add_zero, sum_uCBC_eq]
  change kerNorm P₀ ((∑ i, u i) + (cbVPKer P₀ mγ Λ T -
    2 * I * ((P₀.e ^ 4 / (16 * π ^ 4) * c * W : ℝ) : ℂ))) = _
  simp only [ladKer, xKer, scOutKer, scInKer, sub_eq_add_neg]
  rw [← hc]
  simp only [← kerNorm_add]
  congr 1
  norm_num [u, Fin.sum_univ_succ, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- The shares in the same normalization as the main placements. -/
theorem kerRe_uSF_eq (P₀ : Params) (he : P₀.e ≠ 0) (hm : 0 < P₀.m) {mγ Λ T : ℝ}
    (hmγ : 0 < mγ) (hΛ : 0 < Λ) :
    kerRe P₀ (fun _ _ _ _ => 0) (fun _ _ _ _ => 0) (uSF P₀) mγ Λ T =
      (oneLoopF2 P₀.m mγ - oneLoopF2 P₀.m Λ) * seShellSlope (vpPhotonT P₀.m mγ Λ T) P₀.m / 2 -
        dVm P₀.m mγ Λ * seShellVal (vpPhotonT P₀.m mγ Λ T) P₀.m := by
  let F := oneLoopF2 P₀.m mγ - oneLoopF2 P₀.m Λ
  let V := dVm P₀.m mγ Λ
  let R := vpPhotonT P₀.m mγ Λ T
  let val := seShellVal R P₀.m
  let slope := seShellSlope R P₀.m
  let scale := sCoefLine P₀ * (P₀.e ^ 4 / (32 * Real.pi ^ 4) : ℝ)
  let A : ℝ := P₀.e ^ 6 / (128 * π ^ 6)
  have hsum : (∑ k, uSF P₀ k mγ Λ T) = scale * (↑(F * slope - 2 * V * val) : ℂ) := by
    have hk : dVk P₀.m mγ Λ = -F - V := eq_sub_of_add_eq (dVk_add_dVm hm hmγ hΛ)
    have hmC : (P₀.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    rw [sum_uShare]
    simp only [massKer, shellKer₀, shellKer₁, sCoefVtx, sPauliB0_eq_two_mul hm hmγ hΛ, hk]
    dsimp only [scale, sCoefLine, F, V, slope, val, R]
    push_cast
    field_simp
    ring
  have hscale : scale = I * (A : ℂ) := by
    dsimp only [scale, sCoefLine, A]
    push_cast
    field_simp [show (π : ℂ) ≠ 0 from ofReal_ne_zero.mpr Real.pi_ne_zero]
    ring
  have hA : 64 * π ^ 6 / P₀.e ^ 6 * A = 1 / 2 := by
    dsimp only [A]
    field_simp [he, Real.pi_ne_zero]
    ring
  have hs : kerNorm P₀ (∑ k, uSF P₀ k mγ Λ T) = F * slope / 2 - V * val := by
    rw [hsum, hscale, mul_assoc, ← Complex.ofReal_mul, kerNorm_I_real, ← mul_assoc, hA]
    ring
  simpa only [kerRe, kerNorm, Finset.sum_const_zero, zero_add] using hs

/-- The one-loop Pauli coefficient vanishes at a large photon mass. -/
theorem tendsto_oneLoopF2_one_atTop : Tendsto (oneLoopF2 1) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_const_div_sq 1)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with Lam hLam
    exact (oneLoopF2_nonneg_le_one (by linarith)).1
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with Lam hLam
    exact oneLoopF2_le_inv_sq hLam

/-- The self-energy mass coefficient vanishes at a large photon mass. -/
theorem tendsto_selfVm_atTop : Tendsto selfVm atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_const_div_sq (3 / 2))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Lam hLam
  simpa only [Real.norm_eq_abs] using abs_selfVm_le hLam

private theorem scale_regulators_tendsto {m : ℝ} (hm : 0 < m) :
    Tendsto (fun p : ℝ × ℝ => (p.1 / m, p.2 / m)) (𝓝[>] 0 ×ˢ atTop) (𝓝[>] 0 ×ˢ atTop) := by
  have h₁ : Tendsto (fun x : ℝ => x / m) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa only [id_eq, zero_div] using
        (((continuous_id.div_const m).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with x hx
      exact div_pos hx hm
  have h₂ : Tendsto (fun x : ℝ => x / m) atTop atTop :=
    (tendsto_div_const_atTop_of_pos hm).2 tendsto_id
  exact (h₁.comp tendsto_fst).prodMk (h₂.comp tendsto_snd)

/-- Regulator limit of the Pauli share coefficient. -/
theorem tendsto_oneLoopF2_diff {m : ℝ} (hm : 0 < m) :
    Tendsto (fun p : ℝ × ℝ => oneLoopF2 m p.1 - oneLoopF2 m p.2) (𝓝[>] 0 ×ˢ atTop) (𝓝 (1 / 2)) := by
  have hs := scale_regulators_tendsto hm
  have h₁ := tendsto_oneLoopF2_one.comp (tendsto_fst.comp hs)
  have h₂ := tendsto_oneLoopF2_one_atTop.comp (tendsto_snd.comp hs)
  simpa only [Function.comp_def, sub_zero, ← oneLoopF2_eq_one_div hm] using h₁.sub h₂

/-- Regulator limit of the self-energy mass share coefficient. -/
theorem tendsto_dVm {m : ℝ} (hm : 0 < m) :
    Tendsto (fun p : ℝ × ℝ => dVm m p.1 p.2) (𝓝[>] 0 ×ˢ atTop) (𝓝 (1 / 2)) := by
  have hs := scale_regulators_tendsto hm
  have h₁ := tendsto_selfVm.comp (tendsto_fst.comp hs)
  have h₂ := tendsto_selfVm_atTop.comp (tendsto_snd.comp hs)
  simpa only [Function.comp_def, sub_zero, dVm] using h₁.sub h₂

end QED.ChainProof.SetCRegDisp
